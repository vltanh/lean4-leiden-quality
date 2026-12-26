"""Check the public theorem list, library imports, declaration index and local links."""
import argparse
import json
from pathlib import Path
import re
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
LIBRARY = sorted((ROOT / "LeidenQuality").rglob("*.lean"))
INDEX = ROOT / "docs/declarations.md"
DECL = re.compile(r"^(theorem|lemma|abbrev|def|structure|inductive) (\S+)")
SIGNATURE = re.compile(r"^theorem (\w+)(.*?) := by", re.M | re.S)


def module_name(path):
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def check_proofs():
    sources = [ROOT / "LeidenQuality.lean", *LIBRARY, ROOT / "Palomar/Solution.lean"]
    modules = {module_name(p): p.read_text() for p in sources}
    audit = (ROOT / "scripts/Audit.lean").read_text()
    imports = set(re.findall(r"^import all (\S+)", audit, re.M))
    if imports != modules.keys():
        raise SystemExit(f"Audit import mismatch {imports ^ modules.keys()}")
    reached = set()
    pending = ["LeidenQuality"]
    while pending:
        name = pending.pop()
        if name in reached:
            continue
        reached.add(name)
        pending.extend(re.findall(r"^public import (LeidenQuality\.\S+)", modules[name], re.M))
    if reached != modules.keys() - {"Palomar.Solution"}:
        raise SystemExit(f"Missing library imports {modules.keys() - reached - {'Palomar.Solution'}}")
    for name, source in modules.items():
        if not source.startswith("module\n") or re.search(
            r"\b(sorry|admit|axiom|native_decide)\b|import .*Challenge", source
        ):
            raise SystemExit(f"Check module header, imports and proof terms in {name}")
    challenge = (ROOT / "Palomar/Challenge.lean").read_text()
    signatures = SIGNATURE.findall(challenge)
    if not signatures or signatures != SIGNATURE.findall(modules["Palomar.Solution"]):
        raise SystemExit("Challenge and Solution theorem statements differ")
    expected = [f"Quality.{name}" for name, _ in signatures]
    config = json.loads((ROOT / "Palomar/comparator.json").read_text())
    metadata = (ROOT / "Palomar/formalization.yaml").read_text()
    alignment = re.findall(r"^ +lean: (\S+)$", metadata, re.M)
    if config["theorem_names"] != expected or alignment != expected:
        raise SystemExit("The comparison and metadata must list every statement in source order")
    if config["challenge_module"] != "Palomar.Challenge" or config["solution_module"] != "Palomar.Solution":
        raise SystemExit("Unexpected comparison modules")


def index_text():
    lines = [
        "# Lean declarations", "",
        "The [results guide](results.md) relates the paper to these sources. "
        "Names below use the spelling at the declaration site. Each link opens its source line.", "",
    ]
    for path in [ROOT / "Palomar/Solution.lean", *LIBRARY]:
        link = "../" + path.relative_to(ROOT).as_posix()
        lines.extend([f"## [{module_name(path)}]({link})", ""])
        groups = {"Definitions": [], "Theorems and lemmas": []}
        for number, line in enumerate(path.read_text().splitlines(), 1):
            if match := DECL.match(line):
                kind, name = match.groups()
                group = "Theorems and lemmas" if kind in {"theorem", "lemma"} else "Definitions"
                groups[group].append(f"[`{name}`]({link}#L{number})")
        for title, links in groups.items():
            if links:
                lines.extend([f"**{title}**", "", " · ".join(links), ""])
    return "\n".join(lines)


def check_links():
    for path in [ROOT / "README.md", *(ROOT / "docs").rglob("*.md")]:
        for link in re.findall(r"\]\(([^)\n]+)\)", path.read_text()):
            url = urlsplit(link)
            if url.scheme or not url.path:
                continue
            dest = path.parent / unquote(url.path)
            if not dest.exists():
                raise SystemExit(f"Missing link in {path.name} to {link}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate docs/declarations.md")
    options = parser.parse_args()
    check_proofs()
    expected_index = index_text()
    if options.write:
        INDEX.write_text(expected_index)
    if not INDEX.exists() or INDEX.read_text() != expected_index:
        raise SystemExit("Regenerate the declaration index with python3 scripts/check_sync.py --write")
    check_links()
