# Literature review and attribution for the quality bounds

Reviewed December 23, 2026. The claims below concern optimization of the stated score on finite undirected graphs. They do not assess recovery of a planted partition or the typical performance of an implementation.

## What the deterministic result adds

The closest example identified is the matched pair of cliques in Brandes et al., Theorem 5.1. It gives a bad sequence for greedy agglomeration. Theorem 5.5 of that paper separately deals with arbitrary ties. In this paper the added low-degree vertices force every initial local order for Leiden. Strict subset inequalities certify persistence on every quotient. The optimum can simultaneously approach one, the returned score can approach zero, and connectivity can grow without bound. Below resolution one, a second construction controls moves of pieces after refinement. These distinctions determine the scope of Theorem D.

The review located no earlier result with this combination of algorithm, initialization, quantifiers and quality limits. The searches cannot certify priority. In particular the paper makes no priority claim for matched cliques, the degree correction, the adhesion inequalities, the elementary separation bound, the aggregation rule or the existence of suboptimal modularity heuristics.

## Claim-by-claim comparison

| Source | What is credited and how it enters |
| --- | --- |
| [Newman and Girvan (2004)](https://doi.org/10.1103/PhysRevE.69.026113) | Standard modularity. The diagonal in the matrix convention contributes a partition-independent term and is retained in the reported scores. |
| [Reichardt and Bornholdt (2006)](https://arxiv.org/pdf/cond-mat/0603718) | Configuration null model and resolution parameter. Equation (18) gives the transfer calculation, with the sign for an energy to be minimized. Properties 1–3 include the subset and nonpositive adhesion comparisons. Summing the latter for separated blocks immediately gives the floor $Q_\rho\ge1-\rho$. |
| [Blondel, Guillaume, Lambiotte and Lefebvre (2008)](https://doi.org/10.1088/1742-5468/2008/10/P10008) | Louvain local moves and multilevel aggregation. The hub argument also works if one uses strict best visits and contracts whole blocks. |
| [Traag, Waltman and van Eck (2019)](https://arxiv.org/pdf/1810.08473) | Appendix A gives the degree substitution, scaling, and Algorithm A.2. Lines 3–10 handle aggregation with inherited labels, 13–24 give queue and strict move semantics, and 34–39 restrict refinement. Theorem 4 gives separation on completion. Theorem 11 relates asymptotic stability to subset optimality. Theorem 14 is an additive bound for unweighted CPM. The paper here uses separation, and proves reachability and persistence on its examples directly. |
| [Brandes et al. (2008)](https://snap.stanford.edu/class/cs224w-readings/brandes07modularity.pdf) | Theorem 5.1 has two matched cliques, greedy score zero under adverse ties, and optimum approaching one half. That graph is literally the two-column ordinary grid before hubs are added. Theorem 5.5 uses a different family to show a factor of at least two in the optimum-to-greedy convention for arbitrary ties. The authors also discuss early high-degree and low-degree mergers. Their greedy method selects a pair of communities globally. |
| [Fortunato and Barthélemy (2007)](https://doi.org/10.1073/pnas.0605965104) | Resolution limits concern the objective's choice of scale, which can affect even a global optimum. Our benchmark is that very optimum. |
| [Dinh, Li and Thai (2015)](https://arxiv.org/pdf/1602.01016) | Complexity of approximation and additive algorithms. The unweighted reduction of Theorem 2 explicitly permits parallel edges. It does not establish the trajectory of a specified heuristic on simple graphs. |
| [Kawase, Matsui and Miyauchi (2021)](https://doi.org/10.1016/j.jcss.2020.11.005) | Polynomial-time additive error at most 0.4209, with a guarantee improving at high optimal modularity. The high-optimum examples for Leiden are specific to its move rule. |
| [Aref, Mostajabdaveh and Chheda (2023)](https://arxiv.org/pdf/2302.14698) and [Aref and Mostajabdaveh (2024)](https://doi.org/10.1016/j.jocs.2024.102283) | Empirical comparison with exact modularity maxima, including heuristic shortfalls. Agreement of partition structure and relative score are distinct measures. |

## Other dependencies of the paper

- [Traag, Van Dooren and Nesterov (2011)](https://doi.org/10.1103/PhysRevE.84.016114) introduce CPM. [Felipe, Avrachenkov and Menasché](https://arxiv.org/abs/2509.03834) study individual better responses, stability and their potential-game interpretation.
- [Veldt, Gleich and Wirth (2018)](https://doi.org/10.1145/3178876.3186110) give the LambdaCC disagreement formulation. [Cohen-Addad et al., Lemma 14](https://arxiv.org/pdf/2404.05433) give the insertion-local-optimum cost comparison, including stronger correction terms. Translating a cost bound through an additive constant does not in general preserve its multiplicative factor.
- [Janzer, Tomon and Yip, Theorem 1.2](https://arxiv.org/pdf/2609.37961) supply the positive discrepancy bound below density one half. [Xu and Zhou](https://arxiv.org/abs/2610.02681) supply the bound for graphs far in edit distance from every Turán graph. Both are external inputs to the CPM insertion result. Neither is needed for the deterministic modularity proof.

## Search scope and limitations

The review used public web and scholarly searches, including full-text arXiv searches, publisher records and primary PDFs. Queries combined Leiden, Louvain, modularity maximization, CPM and community detection with the following term groups.

- Worst case, approximation ratio, additive error, optimality gap, local search, arbitrary order, tie breaking, suboptimal partition.
- Clique matching, greedy agglomeration, low degree, local optimum, adhesion, subset optimality, modularity resolution and separation.
- Exact optimization, empirical comparison, unweighted hardness, parallel edges, correlation clustering, insertion local search and positive discrepancy.

Screening distinguished a stable partition from an execution reaching it, a bad schedule from all schedules, a fixed implementation from Algorithm A.2, and an optimization gap from a statistical resolution limit. Unindexed work, other terminology and inaccessible material can lead to omissions. The bibliography records the sources used in the proofs and comparisons.
