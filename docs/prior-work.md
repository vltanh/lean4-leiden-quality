# Prior work on Leiden quality guarantees

[Paper and bibliography](paper/main.pdf) · [Results and formal scope](results.md)

The benchmark is the global optimum of the same score on the same graph. To compare guarantees, one must specify the objective including its additive constant, the class of graphs, which moves are permitted, how a run starts and who chooses the order and ties.

## What a completed run guarantees

[Blondel, Guillaume, Lambiotte and Lefebvre (2008)](https://doi.org/10.1088/1742-5468/2008/10/P10008) describe Louvain's alternation between local vertex moves and contraction. [Traag, Waltman and van Eck (2019)](https://arxiv.org/pdf/1810.08473) interpose a refinement step. The aggregate vertices represent refined pieces, but their initial communities inherit the unrefined labels. This distinction is essential when a poor partition is reached.

| Source location in Traag et al. | What follows | Use here |
| --- | --- | --- |
| Appendix A, Algorithm A.2, lines 3–10, 13–24 and 34–39 | Aggregation with inherited labels, a queue with strictly improving best moves, and refinement inside each community. | The initial permutation covers all vertices. An arbitrary subsequent transfer of aggregate pieces lifts to a transfer of their union, as in Lemma 3.1. |
| Appendix C, Theorem 1 and Figure C.1 | A nondecreasing path to an optimum exists. On a weighted CPM graph at resolution one every greedy order can be forced to score $14$ against $15$. | Theorem B gives quantitative losses from unweighted singleton starts. Theorem D forces a vanishing modularity ratio for all choices on simple graphs with optimum tending to one. |
| Theorems 4 and 11, discussion of Definition 10 | A completed iteration gives separation. Invariance under every possible completed iteration characterizes subset optimality. A single unchanged sample need not certify it. | The universal modularity floor uses separation alone. Persistence on the examples follows directly from subset moves and inherited labels. |
| Appendix E, Theorem 14 | For unweighted CPM, uniform density bounds the additive error by $(1-\gamma)$ times the number of cut edges. The appendix asks for an a priori bound. | Theorem 2.1 uses separation as well to obtain multiplicative guarantees. Corollary 5.3 gives the exact fraction of the additive bound attained on rook graphs. |

[Dollmann (2023), Sections 3.1 and 3.6](https://hpi.de/oldsite/fileadmin/user_upload/fachgebiete/friedrich/documents/Schirneck/Dollmann_bachelor_thesis.pdf) illustrates why reachability needs care. The discussion preceding Theorem 3.5 infers that Leiden can reach an optimum from the existence of a nondecreasing move sequence. Theorem 3.18 concerns subset optimality, and Section 3.6 explicitly distinguishes this from optimality. The missing implication is that the sequence is realizable by the algorithm. In Section 8 of the manuscript every allowed first phase reaches rows from which every refinement quotient is stationary, even though a different partition scores much higher.

## Modularity and greedy algorithms

[Newman and Girvan (2004)](https://doi.org/10.1103/PhysRevE.69.026113) define modularity as the excess of internal edge mass over the degree-based expectation. [Reichardt and Bornholdt (2006), equation (18) and Properties 1–3](https://arxiv.org/pdf/cond-mat/0603718) give the resolution parameter and comparisons of adhesion, with the sign convention of an energy to minimize. Summing nonpositive adhesion between distinct blocks gives $Q_\rho(P)\ge1-\rho$. For $0<\rho\le1$ the upper bound $Q_\rho^*\le1$ then gives the ratio and additive guarantees. The substantive sharpness question is which partitions the algorithm can be forced to return.

| Precedent | Selection and conclusion | Relation to the hub grid |
| --- | --- | --- |
| [Reichardt and Bornholdt, Figure 2](https://arxiv.org/pdf/cond-mat/0603718) | A small degree product can force an early greedy merge across an optimal cut. | Each hub has smaller degree than an ordinary neighbor. The preference holds through the growth of a whole row. |
| [Brandes et al. (2008), Algorithm 1 and Theorem 5.1](https://snap.stanford.edu/class/cs224w-readings/brandes07modularity.pdf) | Globally best pairwise merges on cliques joined by a matching can give zero modularity under adverse ties, with optimum tending to one half. | The matched cliques are the ordinary grid with two columns. The hubs change the local choices for every order and allow the number of columns to grow. |
| [Brandes et al., Theorem 5.5](https://doi.org/10.1109/TKDE.2007.190689) | A different family gives an optimum-to-greedy factor of at least two for arbitrary ties. | The hub construction concerns individual best visits, arbitrary subsequent refinements and the best of all completed runs. |

At standard resolution the hub grid has unbounded vertex connectivity, returned quality tending to zero and optimum tending to one. Below resolution one the proof uses a different family with partial matchings and controls movements of whole pieces after refinement. A regular example establishing sharpness among stable partitions alone does not imply this execution result.

## Other optimization and statistical questions

* [Fortunato and Barthélemy (2007)](https://doi.org/10.1073/pnas.0605965104) study the resolution limit of modularity. A true optimizer may merge small communities. The quality gap here measures the distance in score from that optimizer.
* [Dinh, Li and Thai (2015), Theorem 2](https://arxiv.org/pdf/1602.01016) study approximation hardness. Their unweighted reduction permits parallel edges. The examples here specify the trajectories of a particular algorithm on simple graphs.
* [Kawase, Matsui and Miyauchi (2021)](https://arxiv.org/abs/1601.03316) prove an expected additive error bound of $0.4209$ and an optimum-dependent guarantee. [García-Soriano and Miyauchi (2026), Section 4.6, Algorithm 5 and Theorem 4.16](https://arxiv.org/pdf/2609.35453v2) give $0.3790$ by semidefinite rounding. Those algorithms can use global information. The sharp loss in Theorem D concerns Leiden's particular local rule.
* [Aref, Mostajabdaveh and Chheda (2023)](https://arxiv.org/pdf/2302.14698) and [Aref and Mostajabdaveh (2024)](https://doi.org/10.1016/j.jocs.2024.102283) compare heuristic scores and partitions with exact optima. Structural similarity and relative score can behave differently. Theorem D quantifies the score gap on explicit families.

## CPM, coalitions and correlation clustering

[Traag, Van Dooren and Nesterov (2011)](https://doi.org/10.1103/PhysRevE.84.016114) introduce the Constant Potts Model. [Felipe, Avrachenkov and Menasché, equation (23)](https://arxiv.org/pdf/2509.03834) connect CPM with better responses of individual players. [Feldman, Lewin-Eytan and Naor (2015)](https://doi.org/10.1145/2742345) analyze equilibrium inefficiency in hedonic clustering games. An individual deviation, a jointly profitable transfer from a block and an insertion from many blocks have different acceptance tests. Theorems A and C use the change in total quality.

For $m$ unweighted edges the following objectives have the same optimizers. A multiplicative guarantee depends on the choice of origin.

| Objective | Normalization | Reference |
| --- | --- | --- |
| CPM, maximize | $H(P)=\sum_C(e(C)-\gamma\binom{\lvert C\rvert}{2})$ | [Traag et al.](https://doi.org/10.1103/PhysRevE.84.016114) |
| LambdaCC, minimize | $(1-\gamma)m-H(P)$ | [Veldt, Gleich and Wirth (2018), Section 3](https://arxiv.org/pdf/1712.05825) |
| LambdaPrime, minimize | $m-H(P)$ | [Gan et al. (2020), Sections 2 and 2.1](https://arxiv.org/pdf/1910.06435) |

[Cohen-Addad et al. (2024), Definition 12 and Lemma 14](https://arxiv.org/pdf/2404.05433) analyze insertion local search for correlation clustering. Summing their insertion inequalities gives the signed comparison $H(Q)+H(P\wedge Q)\le2H(P)$ of Proposition 6.1, where $P\wedge Q$ consists of block intersections. Their argument also gives the factor-two disagreement guarantee. The common refinement can have strongly negative CPM quality. The exceptional grids attain equality in the signed inequality, and the discrepancy argument bounds this negative term at other resolutions.

## Positive discrepancy

Write $p$ for the internal edge density of a block of size $k$ and $d=p(k-1)$. Lemma 6.2 bounds its positive discrepancy by its CPM contribution. If $p$ exceeds $\gamma$ by a fixed amount, the contribution is already quadratic. When the densities are close, the following estimates enter Theorem 6.3.

* [Janzer, Tomon and Yip (2026), Theorem 1.2](https://arxiv.org/pdf/2609.37961) give $\Omega_\varepsilon(kd^{1/3})$ for $1\le d\le(1/2-\varepsilon)k$. For fixed $\gamma<1/2$ this yields order at least $k^{4/3}$.
* [Xu and Zhou (2026), Theorem 1.2](https://arxiv.org/pdf/2610.02681) and independently [Yip (2026), Theorem 1.4](https://arxiv.org/pdf/2610.01657) give $\Omega_\varepsilon(k^{5/4})$ for graphs at edit distance at least $\varepsilon k^2$ from every balanced Turán graph. For fixed $\gamma>1/2$ away from the values $1-1/r$, even the edge counts imply the required distance for large $k$.

These are external mathematical inputs to the manuscript. [Insertion.lean](../LeidenQuality/Insertion.lean) proves the algebraic transfer. The modularity construction and the finite CPM comparisons are independent of these discrepancy estimates.

## Related formalizations

* [lean4-leiden](https://github.com/formal-network-science/lean4-leiden) treats the Leiden paper, including [greedy reachability](https://github.com/formal-network-science/lean4-leiden/blob/main/Leiden/Reachability/Greedy.lean) and qualitative guarantees.
* [lean4-louvain](https://github.com/formal-network-science/lean4-louvain) formalizes the multilevel algorithm of Blondel et al. [lean4-fortunato2007](https://github.com/formal-network-science/lean4-fortunato2007) treats the resolution limit.
* [lean4-leiden-convergence](https://github.com/vltanh/lean4-leiden-convergence) studies how long an improving move can remain undiscovered. Here a poor partition can persist even if the search continues indefinitely.

The mathematical library depends on [Mathlib](https://github.com/leanprover-community/mathlib4). Its [visit relation](../LeidenQuality/Visits.lean) and [quotient weights](../LeidenQuality/Aggregate.lean) are defined locally.

## Search scope

The review through 25 December 2026 covered web and full-text arXiv searches, primary PDFs, publisher records and Lean repositories. Searches combined Leiden, Louvain, modularity maximization and CPM with terms for approximation ratios, additive error, greedy local search, ties, singleton initialization, matched cliques, adhesion, subset optimality, hedonic games and price of anarchy. Searches for insertion local search, LambdaCC, LambdaPrime, positive discrepancy and Turán stability traced the other proof inputs.

The closest matches concern different move rules, graph classes or quantifiers. The search did not identify a prior result combining a singleton start, all visit orders and refinements, growing vertex connectivity and simultaneous limits of zero and one for the returned and optimal modularities. Unindexed sources or different terminology can hide related results. This comparison does not establish priority.
