# Source layout

[Results by theorem](results.md) · [Declaration index](declarations.md) · [Reproduction](verification.md)

[LeidenQuality.lean](../LeidenQuality.lean) imports the mathematical library. The library uses finite labelings, so equivalent partitions can have different names for their blocks. Pair sums, moves and scores depend only on which labels agree.

## Signed weights and local moves

| Source | Contents |
| --- | --- |
| [Base](../LeidenQuality/Base.lean) | Ordered scores, inserting a set, pair contributions, the common refinement and disagreement costs |
| [Lower](../LeidenQuality/Lower.lean), [CPM](../LeidenQuality/CPM.lean), [Cuts](../LeidenQuality/Cuts.lean) | Fibres, internal excess, single-vertex and edge cuts, uniform density, separation and subset moves |
| [Aggregate](../LeidenQuality/Aggregate.lean), [Visits](../LeidenQuality/Visits.lean) | Pulling cuts back through refinements, exact move increments, visits, covering lists and fixed partitions |

## Size, weights and sparsity

| Source | Contents |
| --- | --- |
| [Margin](../LeidenQuality/Margin.lean), [Weighted](../LeidenQuality/Weighted.lean), [Equality](../LeidenQuality/Equality.lean) | Edge margins, compensation for leaves at a common neighbor, block mass and its equality case |
| [Envelope](../LeidenQuality/Envelope.lean), [Sparsity](../LeidenQuality/Sparsity.lean), [Binary](../LeidenQuality/Binary.lean) | Gains between blocks, degree and induced density bounds, unweighted inequalities and a sharp path |
| [Star](../LeidenQuality/Star.lean), [Padding](../LeidenQuality/Padding.lean), [Four](../LeidenQuality/Four.lean) | Star rows and clique columns, finite comparisons at each size, weighted square |
| [Extensions](../LeidenQuality/Extensions.lean) | Core bonuses, leftover vertices, path cuts and sparse column comparisons |

## Random initial orders

| Source | Contents |
| --- | --- |
| [Leaves](../LeidenQuality/Leaves.lean), [Orders](../LeidenQuality/Orders.lean) | Private leaves, center moves, block upper bounds, relative permutation ranks and the favorable event |
| [Matching](../LeidenQuality/Matching.lean), [Pools](../LeidenQuality/Pools.lean), [Incidence](../LeidenQuality/Incidence.lean) | Matched pairs, early arrivals, independent noncenters, star transfers and successive time intervals |

## Insertions and optima

| Source | Contents |
| --- | --- |
| [Grid](../LeidenQuality/Grid.lean), [Examples](../LeidenQuality/Examples.lean) | Row variance, interaction bounds, gains, scores and exact ratios |
| [Realization](../LeidenQuality/Realization.lean), [Traps](../LeidenQuality/Traps.lean) | Cell counts of a labeling, optimal columns and stability against selections |
| [Insertion](../LeidenQuality/Insertion.lean) | Discrepancy comparison, meet loss, spectral estimates, rounding and the affine example |

## Resolution modularity

| Source | Contents |
| --- | --- |
| [Moves](../LeidenQuality/Moves.lean), [Regular](../LeidenQuality/Regular.lean) | Weighted row choices, the separation floor, matching cuts and parameters for regular examples |
| [HubGrid](../LeidenQuality/HubGrid.lean), [Threshold](../LeidenQuality/Threshold.lean) | Adjacency, degrees, volume, signed scores and exact row stability at the endpoints |
| [Deterministic](../LeidenQuality/Deterministic.lean), [Extremal](../LeidenQuality/Extremal.lean) | Covering orders, all refinements, deletion paths, fixed width and balanced hub assignments |
| [Cells](../LeidenQuality/Cells.lean), [Resolution](../LeidenQuality/Resolution.lean) | Partial matchings and stopping tests, normalization, maximizing labelings and the deterministic gap |

## Paper and verification

[The manuscript](paper/main.tex) uses `amsart` and includes the [section sources](paper/sections/) and figures drawn in TikZ. The [README diagram](figures/hub-grid.svg) shows the first local phase. [Prior work](prior-work.md) distinguishes the optimization, execution and statistical questions.

[Challenge](../Palomar/Challenge.lean) defines the comparison problems using Mathlib. [Solution](../Palomar/Solution.lean) imports the library and proves the same statements. The [comparator](../Palomar/comparator.json) selects the declarations in [the metadata](../Palomar/formalization.yaml). The [scripts](../scripts/) implement the local checks.
