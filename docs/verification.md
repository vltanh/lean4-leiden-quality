# Verification and reproduction

[Results and scope](results.md) · [Source layout](layout.md) · [Paper](paper/main.pdf)

## Lean and Mathlib

Use [elan](https://github.com/leanprover/elan) from the repository root. [lean-toolchain](../lean-toolchain) selects Lean 4.37.1. [The manifest](../lake-manifest.json) pins Mathlib and its transitive dependencies.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
```

[Challenge](../Palomar/Challenge.lean) imports Mathlib and states the problems with its own definitions. Its deliberate `sorry` placeholders produce warnings. [Solution](../Palomar/Solution.lean) imports [LeidenQuality](../LeidenQuality.lean), whose proofs do not import Challenge. The comparator checks the selected statements against the solution and runs the configured kernels.

[Audit.lean](../scripts/Audit.lean) imports each local proof module with `import all` so that private definitions and opaque theorem bodies are visible to the traversal. It inspects the transitive axioms of the declarations in the library and Solution, failing on any outside `propext`, `Classical.choice` and `Quot.sound`. It prints the dependencies of the comparison theorems.

[check_sync.py](../scripts/check_sync.py) checks library imports, audit coverage, the text of the theorem statements, the ordered names in the comparator and metadata, the declaration index and local Markdown file links. Regenerate the [index](declarations.md) with `python3 scripts/check_sync.py --write` when declarations move. The Lean comparator checks elaborated terms independently of the text comparison.

## Conventions and quantifiers

* A labeling `p : V → L` represents its nonempty fibres. The [matrix score](../LeidenQuality/Base.lean) sums both orientations of each pair. Thus CPM uses `score = 2H`. The [grid objective](../LeidenQuality/Realization.lean) is scaled by $2a$ relative to $H$.
* [Modularity](../LeidenQuality/Resolution.lean) uses $M=\sum_{uv}A_{uv}=2m$ and retains the negative diagonal in $A-\rho dd^\mathsf{T}/M$. The score divided by $M$ is $Q_\rho$. The diagonal cancels in differences between labelings.
* [Local.Visit](../LeidenQuality/Visits.lean) sums weights from the visited vertex to the other vertices in each candidate block. Staying is compulsory on a tie with the current block. A move goes to any maximizing label with a strictly better, nonnegative offer. Unused labels give the zero offer of a fresh singleton.
* [Quality.deterministic](../Palomar/Solution.lean) quantifies over $\rho\ge1$, $\varepsilon>0$ and any requested lower threshold for the width. Its maximizing labeling competes against every labeling into a type with decidable equality. Run existence holds for every finite visit list. The row identity and quality comparisons require the list to cover every vertex.
* [Quality.inheritance](../Palomar/Solution.lean) assumes `SubsetOptimal p B` and $p=c\circ r$, where $r$ labels the refined pieces and $c$ gives their inherited labels. Write $B(S,T)$ for the total weight from $S$ to $T$. The [outgoing-cut inequalities](../LeidenQuality/Cuts.lean) require $B(S,D)\le B(S,C\setminus S)$ for every $S\subseteq C$ and every target $D$ (another block or $\varnothing$). Each [quotient cut](../LeidenQuality/Aggregate.lean) equals the cut between the corresponding unions of pieces. Thus $c$ satisfies the same inequalities and every run under the outgoing offer rule leaves $c$ unchanged. The paper applies this result repeatedly to Algorithm A.2 and interprets the queue.
* For symmetric $B$, transferring $S$ from $C$ to $D$ changes the ordered-pair score by $2(B(S,D)-B(S,C\setminus S))$. For asymmetric $B$, the incoming contribution $B(D,S)-B(C\setminus S,S)$ can differ from the outgoing one, so the inequalities alone do not rule out a score increase.
* Finite inequalities in the [CPM results](results.md) compare scores directly or after clearing positive denominators. Statements involving ratios assume positive optima. External discrepancy results enter the manuscript only.

## Independent finite checks

Run `bash scripts/check.sh` with Python 3.10 or later, standard library only, with assertions enabled. Exact tests use integer gains or rational arithmetic. Simulations use fixed seeds. Their output includes the inputs and observed values for comparison with Appendix A.

| Script | Check |
| --- | --- |
| [deterministic.py](../scripts/deterministic.py) | Enumerate all reachable local states on small hub grids, allow every maximizing strict transition, test subset gains across the stability endpoints and check the occupancy at zero marginal gains. Bound all block profiles for sample tall grids and verify the cyclic offsets below resolution one. |
| [general.py](../scripts/general.py) | Compare with exact optima on small labeled graphs, test weighted equality, star padding, arbitrary cores, pools, arrival conditions and the priority rule. |
| [verify.py](../scripts/verify.py) | Compute small optima by subset dynamic programming, simulate the initial queue and compare row and column scores for regular examples. |
| [strict.py](../scripts/strict.py) | Enumerate selections of the small strict grid and check affine eigenvalue estimates with rational arithmetic. |

Finite tests cover the specified examples. The asymptotic arguments and their hypotheses appear in the [paper](paper/main.pdf).

## Paper build

```sh
bash scripts/paper.sh
```

The script runs pdfLaTeX from [docs/paper](paper/) and writes `.lake/paper/main.pdf`. It checks the final log for unresolved references and citations, multiply defined labels, LaTeX warnings and overfull boxes. The [CI workflow](../.github/workflows/lean.yml) lists the TeX Live packages. The bibliography and TikZ figures are included in the sources.

## Palomar files

| Purpose | Path |
| --- | --- |
| Independent statements | [Palomar/Challenge.lean](../Palomar/Challenge.lean) |
| Proofs for comparison | [Palomar/Solution.lean](../Palomar/Solution.lean) |
| Comparator configuration | [Palomar/comparator.json](../Palomar/comparator.json) |
| Metadata and statement alignment | [Palomar/formalization.yaml](../Palomar/formalization.yaml) |
| Manual mechanical preflight | [palomar-preflight.yml](../.github/workflows/palomar-preflight.yml) |

The [Palomar verifier](https://github.com/PalomarRegistry/PalomarSubmission/tree/e6254aed82dfc3bace3b4a7109c2c29a1cca56e8) uses a frozen Challenge environment, protected exports and a mandatory con-ron replay. The manually dispatched workflow checks the selected Git revision under that verifier. Local runs use the pinned project dependencies and do not constitute a hosted preflight.
