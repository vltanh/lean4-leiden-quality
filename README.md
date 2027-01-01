# Approximation guarantees for Leiden community detection, in Lean 4

[![Lean Action CI](https://github.com/vltanh/lean4-leiden-quality/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/vltanh/lean4-leiden-quality/actions/workflows/lean.yml?query=branch%3Amain)

**Every run can return modularity $0.0099$ on a graph whose optimum exceeds $0.98$.** Make the rows and columns of a rectangular grid cliques, then give each row a private vertex joined to the whole row. Use $100$ columns, $10{,}000$ rows and standard modularity. Starting from singletons, Leiden returns the rows for every visit order, tie choice and refinement. Even choosing the best of arbitrarily many completed runs gives the same score.

[Manuscript (PDF)](docs/paper/main.pdf) · [AMS-LaTeX source](docs/paper/main.tex) · [Results by theorem](docs/results.md) · [Prior work](docs/prior-work.md) · [Verification](docs/verification.md)

![A grid with clique rows and columns and one square hub per row. After a covering sequence the communities are the rows with their hubs.](docs/figures/hub-grid.svg)

*In the small example each ordinary vertex has degree $5$ and its hub has degree $3$. At resolution one the first offer from the hub is $1-15/54$, greater than the $1-25/54$ from another adjacent singleton. Tall grids make the quality gap large.*

## Definitions

For a graph with $m>0$ edges, write $e(C)$ for the number of internal edges and $\operatorname{vol}(C)$ for the sum of degrees in $C$. Resolution modularity and the Constant Potts Model (CPM) use

$$
Q_\rho(P)=\sum_{C\in P}\left(\frac{e(C)}m-\rho\left(\frac{\operatorname{vol}(C)}{2m}\right)^2\right),
\qquad
H(P)=\sum_{C\in P}\left(e(C)-\gamma\binom{|C|}{2}\right).
$$

For symmetric weights, a partition is **subset optimal** if no transfer of a subset of one block to another block or to a new block increases the score. **Uniform density** tests splits and **separation** tests whole-block merges. An **insertion** can draw vertices from any blocks to make a new one. A **covering sequence** visits every vertex at least once, allowing repetitions.

An asterisk denotes the maximum over all partitions of the same graph. Ratios use positive optima. Statements about runs use exact arithmetic and the strictly improving best moves of [Algorithm A.2](https://arxiv.org/pdf/1810.08473).

## Results

| Paper | Guarantee | Scope |
| --- | --- | --- |
| [Theorem A](docs/paper/sections/bounds.tex) | For $0<\gamma<1$ the least subset optimal CPM ratio on unweighted graphs with $n$ vertices and an edge lies between $1/(1+3\gamma n)$ and $\min\{1,4/(1+\gamma n)\}$. | The lower bound needs only splits and merges. The upper examples are connected. The numerator $4$ is optimal uniformly over size and resolution. |
| [Theorem B](docs/paper/sections/singletons.tex) | At fixed $\gamma$, a uniform initial order can give ratio $O_\gamma(\sqrt{\log n/n})$ with probability tending to one, for every tie rule. | [Growing vertex connectivity](docs/paper/sections/connectivity.tex) is possible, with independent uniform ties and a different rate below $1/2$. |
| [Theorem C](docs/paper/sections/insertions.tex) | Under all insertions the worst CPM ratio has order $1/n$ exactly at $\gamma=1-1/r$ for integers $r\ge2$. For $0<\rho\le1$ the infimum of the subset optimal modularity ratio is $1-\rho$. | Strict insertion examples have connectivity proportional to $n$. The [modularity infimum](docs/paper/sections/modularity.tex) holds even on connected regular graphs. |
| [Theorem D](docs/paper/sections/deterministic.tex) | For $0<\rho\le1$ the sharp ratio infimum is $1-\rho$ and the additive loss supremum is $\rho$, even for the best completed run. For each $\rho\ge1$ every run can have positive score tending to zero while the optimum tends to one. | Singleton starts on connected simple graphs of growing vertex connectivity. |

### Lean statements

The [Challenge](Palomar/Challenge.lean) defines the objects independently of the proof library. The [Solution](Palomar/Solution.lean) proves the following comparisons in namespace `Quality`.

| Declarations | What they establish |
| --- | --- |
| `volume_formula`, `floor_bounds` | The matrix formula with diagonal terms and the ratio and additive bounds from separation. |
| `simple`, `robust`, `deterministic` | The hub graph, paths after deletions, an actual maximizing labeling and simultaneous quality gaps for every covering run at $\rho\ge1$. |
| `stability_iff`, `covering` | Exact weak and strict stability thresholds and forced rows below the upper endpoint. |
| `inheritance` | Every refinement quotient preserves the outgoing-cut inequalities. Visits under the outgoing offer rule leave the inherited labels unchanged. |
| `weighted_mass`, `weighted_equality`, `weighted_ratio` | Sharp block contributions under an edge margin, the equality characterization and a comparison with any competing partition. |
| `binary_sharp`, `binary_ratio`, `binary_degree`, `binary_sparse` | An extremal path and bounds using nonsingleton support, maximum degree and maximum induced average degree. |
| `star_grids`, `weighted_square` | Stable star rows compared with clique columns and arbitrarily small ratios on a weighted square. |
| `order_count`, `meet_bound` | The favorable permutation count and the signed intersection inequality for insertions. |
| `rook_grids` | Rows can score an arbitrarily small fraction of the optimal column score while resisting every insertion that splits at most one row. |
| `prism` | At $\gamma=1-1/a$ with $a\ge2$ columns, $2a-1$ rows and $t\ge1$ vertices per cell, no insertion improves the rows. The optimal columns score $t+1$ times as much. |

`Quality.inheritance` allows asymmetric weights. For a subset $S$ of a block $C$, `SubsetOptimal` requires that the weight from $S$ to $C\setminus S$ be nonnegative and at least the weight from $S$ to each other block. A visit compares these outgoing weights for a single vertex. For symmetric weights, the change in the ordered-pair score is twice the change in outgoing weight. For asymmetric weights, incoming weights can make a transfer profitable even when every outgoing-cut test passes.

The [results guide](docs/results.md) separates the formal statements from their use in the manuscript. The full randomized algorithm, asymptotic probability estimates, external discrepancy theorems, strict insertion constructions and the complete sharpness argument below resolution one are outside the Lean proofs.

## Proof outline

**Forced rows.** Let $a,b\ge2$ be the numbers of ordinary columns and rows. Set $d=a+b-1$, $U=a(a+b)$ and $M=bU$. A whole-row merge and the split of one ordinary vertex give the exact closed interval of subset optimality

$$
\frac{b}{a+b}\le\rho\le\frac{aM}{d(U-d)}.
$$

Strict stability holds in the interior. Below the upper endpoint, the hub attracts every ordinary vertex even when ordinary pairs have negative signed weight. Every transfer of aggregate vertices lifts to a transfer of their union, so subset optimality persists. For $b=a^2$ the row score $(a+1)/(a+b)-\rho/b$ tends to zero while the columns give at least $(b-1)/(a+b)-\rho/a$. [Thresholds](LeidenQuality/Threshold.lean) · [Arbitrary visits](LeidenQuality/Visits.lean) · [Maximizing labelings](LeidenQuality/Resolution.lean)

**CPM bounds.** If every positive weight is at least $\gamma+\mu$ for $\mu>0$, a uniformly dense nonsingleton block $C$ earns at least $\mu |C|/3$. Equality requires $\mu=\gamma$ and a path on three vertices with both edge weights $2\gamma$. Separation rules out edges between singleton blocks and limits the total gain on pairs in distinct blocks. Comparing the total possible gain with the block bound gives the size guarantee. [Block estimate](LeidenQuality/Weighted.lean) · [Equality](LeidenQuality/Equality.lean) · [Gain bound](LeidenQuality/Envelope.lean)

**Random initial orders.** Give each of $201$ clique vertices $20{,}099$ private leaves and take $\gamma=1/2$. With probability at least $99\%$, every center sees a leaf before its first visit. The resulting pairs keep exactly $1\%$ of optimum. The [permutation argument](LeidenQuality/Orders.lean) counts the event by relative ranks within each family.

## Prior work

[Traag, Waltman and van Eck](https://arxiv.org/pdf/1810.08473) give the move rule, the separation and stability guarantees, an additive CPM bound and a weighted example where greedy orders miss the optimum. [Brandes et al.](https://doi.org/10.1109/TKDE.2007.190689) analyze global greedy merges on matched cliques. `Quality.meet_bound` adapts [Lemma 14 of Cohen-Addad et al.](https://arxiv.org/pdf/2404.05433) to signed scores by summing the insertion inequalities over the blocks of a competing partition. The [literature review](docs/prior-work.md) traces the hypotheses, related Lean projects and discrepancy inputs.

## Verification

Use [elan](https://github.com/leanprover/elan), Python 3.10 or later and a TeX distribution with AMS-LaTeX, Latin Modern and TikZ. The project pins Lean and Mathlib at 4.37.1.

```sh
lake exe cache get
lake build
lake env lean scripts/Audit.lean
python3 scripts/check_sync.py
lake env lake comparator --config=Palomar/comparator.json
bash scripts/check.sh
bash scripts/paper.sh
```

The paper build writes `.lake/paper/main.pdf`. Only the independent Challenge contains deliberate `sorry` placeholders. The [audit](scripts/Audit.lean) checks the proof library and Solution against `propext`, `Classical.choice` and `Quot.sound`.

[Source layout](docs/layout.md) · [Lean declarations](docs/declarations.md) · [Reproduction details](docs/verification.md) · [Formalization metadata](Palomar/formalization.yaml) · [Credits](docs/CREDITS.md) · [Apache-2.0](LICENSE)
