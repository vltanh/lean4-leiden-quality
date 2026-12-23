# Approximation guarantees for Leiden community detection

[Read the paper (PDF)](leiden_quality.pdf) · [Self-contained AMS-LaTeX source](leiden_quality.tex) · [Lean entry point](LeidenQuality.lean) · [Axiom audit](checks/lean-audit.txt) · [Independent checks](checks/general-results.txt)

For the Constant Potts Model (CPM), write $H(P)$ for internal edge weight minus $\gamma$ times the number of internal unordered pairs. Write $H^*$ for the maximum over partitions. A partition is subset optimal if moving any subset of one community into another community or into a fresh block cannot improve its score.

## Main results

For a simple unweighted graph with an edge, let $R(n,\gamma)$ be the worst fraction $H(P)/H^*$ among subset optimal partitions on $n$ vertices. For every $0<\gamma<1$ and $n\ge2$, Theorem A proves

$$
\frac{1}{1+4\gamma n} \le R(n,\gamma) \le \min\left\{1,\frac{9}{1+\gamma n}\right\}.
$$

This holds even for connected graphs. The lower bound needs only nonimproving splits and whole-block merges. Thus a uniform constant guarantee holds along a sequence of resolutions exactly when $\gamma n$ remains bounded. If $\gamma n$ tends to zero, the worst ratio tends to one.

| Question | Answer | Paper |
| --- | --- | --- |
| How do degree bounds help? | Over all sizes the worst ratio is of order $1/\Delta$ under a maximum degree cap $\Delta$, and $\gamma/D$ under a degeneracy cap $D\ge3$. | Theorems 2.1 and 2.4 |
| What changes with weights? | Positive weights separated above the resolution give an explicit guarantee. Four vertices suffice for arbitrarily poor ratios with weights in $[0,1]$. | Theorem 2.1 and Example 2.2 |
| Can Leiden actually reach a bad partition? | From singletons, a uniform initial permutation can yield vanishing quality relative to optimum with probability tending to one at any fixed resolution, even with growing vertex connectivity. | Theorems 3.2 and 4.1 |
| Can every initial order fail? | One fixed singleton priority rule on a labeled unweighted graph gives order $1/n$ for every order at fixed resolution. | Section 3.3 |
| What if any set may form a new community? | An inverse-linear worst ratio persists precisely at $\gamma=1-1/r$ for integers $r\ge2$. Other resolutions still admit vanishing ratios. | Sections 5 and 6 |
| What about resolution modularity? | For $0<\rho\le1$ the sharp infimum of the ratio is $1-\rho$, even on connected regular graphs. | Theorem 7.1 |

The random-start statements use Algorithm A.2 of [Traag, Waltman and van Eck](https://arxiv.org/abs/1810.08473) with strictly improving best moves. The private-leaf example works for all tie rules. For instance, with resolution 1/2, a clique of 201 centers and 20,099 private leaves per center yields exactly 1% of optimum with probability at least 99%. For growing connectivity the proof works for every tie rule at or above 1/2, and for independent uniform tie-breaking below 1/2. The worst stable ratio is a different quantity from the typical ratio for a random start. The paper makes no timing or quality claim for any specific software package.

## Reading the paper

Theorem A gives the worst stable quality as a function of size, resolution and sparsity. Theorem B concerns actual runs from singletons. Theorem C covers stronger insertion moves and resolution modularity. Table 1 records the exponent gaps for arbitrary insertions. Section 8 lists the open questions.

## Reproduce

The project pins Lean 4.26.0 and Mathlib at the matching commit. With elan installed, run

```sh
lake update
lake exe cache get
lake build
lake env bash checks/rebuild.sh
python3 -B checks/general.py
python3 -B checks/verify.py
python3 -B checks/strict.py
pdflatex -halt-on-error leiden_quality.tex
pdflatex -halt-on-error leiden_quality.tex
pdflatex -halt-on-error leiden_quality.tex
```

The recorded verification ran the direct Lean commands in [rebuild.sh](checks/rebuild.sh) with a populated LEAN_PATH and prebuilt Mathlib dependencies. It compiles into a fresh directory with warnings as errors. All 23 modules and the root import passed. [Audit.lean](checks/Audit.lean) prints the dependencies of all 161 named lemmas and theorems. Only propext, Classical.choice and Quot.sound occur. The project contains no admitted goals, custom axioms or native_decide proofs.

The Python checks require Python 3.10 or newer, the standard library and assertions enabled. The paper uses AMS-LaTeX, geometry, microtype, booktabs, TikZ, xcolor and hyperref. The single LaTeX file contains both diagrams and the bibliography. Appendix A describes the precise scope of the machine-checked proofs.

## Formalization map

Names below are relative to the Lean namespace `Leiden`. General scores count both orientations and equal twice paper quality. Grid scores are scaled by $2a$ with $a$ columns and $z=a\gamma$. A finite labeling determines a partition, permitting empty labels.

| Topic | Lean declarations | Scope |
| --- | --- | --- |
| Graphs and partitions | [Cuts](LeidenQuality/Cuts.lean) · `SubsetOptimal.separated`, `Dense.refine_le` | Subset transfers imply separation. Refinement cannot improve a uniformly dense partition. |
| Aggregation | [Aggregate](LeidenQuality/Aggregate.lean) · `cut_lift`, `SubsetOptimal.aggregate` | Arbitrary pieces refining the old labels, with arbitrary signed weights summed on the quotient. |
| Unweighted and weighted bounds | [Margin](LeidenQuality/Margin.lean) · [Envelope](LeidenQuality/Envelope.lean) · `clipped_lower`, `Dense.margin`, `envelope`, `weighted_ratio`, `uniform_ratio` | Finite graph inequalities, including the bound from potential gains across old blocks and the mass of nonsingletons. [CPM](LeidenQuality/CPM.lean) gives the small-cut alternative. |
| Structural bounds | [Sparsity](LeidenQuality/Sparsity.lean) · `cover_bound`, `degree_ratio`, `sparse_ratio` | Bounds from positive incident weight and induced average degree. [Extensions](LeidenQuality/Extensions.lean) checks the transfer and score inequalities of the sparse constructions. |
| Sharp examples | [Star](LeidenQuality/Star.lean) · `Star.varying`, [Four](LeidenQuality/Four.lean) · `Four.arbitrarily_bad` | Explicit simple star grids and four-vertex weighted graphs, all subset moves and both candidate scores. `Sharp.padded` checks the rounding inequality. The connected padding and sparse graph assembly are paper arguments. |
| Private leaves and arbitrary cores | [Leaves](LeidenQuality/Leaves.lean) · [Orders](LeidenQuality/Orders.lean) · `Leaves.saturation`, `Leaves.queue`, `Leaves.order_count`, `Leaves.core_bonus`, `Leaves.bonus_cap` | Load recurrence, queue condition, exact count over labeled orders, subset inequalities and the extra quality per core block. |
| Growing connectivity | [Matching](LeidenQuality/Matching.lean) · [Pools](LeidenQuality/Pools.lean) · [Incidence](LeidenQuality/Incidence.lean) · `uncovered_matching`, `Leaves.pool_bound`, `Incidence.windows`, `Incidence.stable` | Matching and star stability on labeled graphs, the permutation union bound, deterministic window induction and local choices. The progression construction, probability estimates for its windows, connectivity and interpretation of the pseudocode are proved in the paper. |
| Grids and insertions | `Grid.count_identity`, `Grid.inserted`, `Grid.rook_optimal`, `Grid.prism_optimal`, `Grid.no_factor`, `Grid.no_insertion` | Count matrices, partition scores, exact optima, insertion inequalities and quantified examples. The strict cycle modification is proved in the paper. |
| Arbitrary insertions | `meet_bound`, `disagreement_bound`, `overlap_guarantee`, `Insertion.discrepancy`, `Insertion.certificate`, `Insertion.affine_ratio` | General signed pair inequalities and finite numerical estimates. The projection argument, graph assembly, strictness, asymptotic deductions and external discrepancy results are outside Lean. |
| Modularity | `Modularity.floor`, `Modularity.all_cuts`, `Modularity.parameters`, `Modularity.sharp` | Merge bound, cut inequalities, matching bounds and arbitrarily large integer parameters within every tolerance. The regular graph construction and modularity interpretation are in the paper. |

The formalization does not implement the entire randomized Leiden algorithm. The paper identifies its queue behavior with the verified local and aggregate arguments.

## Independent checks

- [general.py](checks/general.py) enumerates all 216,712 combinations of nonempty labeled graphs on two through five vertices, partitions and four resolutions. It checks every applicable bound against the exact optimum, tests the new graph families and verifies the private-priority examples on all 1,440 orders. [Results](checks/general-results.txt)
- [verify.py](checks/verify.py) implements the local moving phase, tests subset moves and insertions on small grids and optimizes small instances by exact subset dynamic programming. [Results](checks/results.txt)
- [strict.py](checks/strict.py) checks every selection of 18 vertices on a strictly stable example and computes directional eigenvalues for the affine construction in exact rational arithmetic. [Results](checks/strict-results.txt)
