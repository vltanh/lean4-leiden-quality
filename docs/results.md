# Results and formal scope

[Paper](paper/main.pdf) · [Exact Lean statements](../Palomar/Challenge.lean) · [Proofs](../Palomar/Solution.lean) · [Declaration index](declarations.md)

The main theorems concern different classes of partitions. Theorem A minimizes over stable partitions, Theorem B samples a run, Theorem C changes the allowed moves or the objective, and Theorem D allows the best completed run on a given graph. The entries below distinguish the Lean statements from arguments in the paper. Results in namespace `Quality` are checked by the comparator.

## Theorem A. Size, resolution and sparsity

[Section 2](paper/sections/bounds.tex) uses $H(P)=\sum_C(e(C)-\gamma\binom{|C|}{2})$, $0<\gamma<1$. Let $N$ count vertices in nonsingleton blocks of $P$. For a uniformly dense, separated partition of a simple unweighted graph with an edge,

$$
\frac{H^*}{H(P)}\le\min\left\{1+\frac{3\gamma}{2}(2n-N-2),\ 3\Delta,\ \frac{3d}{\gamma}\right\},
\qquad d=\max_{S\ne\varnothing}\frac{2e(S)}{|S|}.
$$

For positive weights in $[\gamma+\mu,\gamma+\rho]$ with $0<\mu\le\rho$, set $D_+=\max_u\sum_{v\ne u}\max(A_{uv}-\gamma,0)$. The weighted comparison is

$$
H(P)\ge\frac{\mu N}{3},\qquad
\frac{H^*}{H(P)}\le\min\left\{1+\frac{3\gamma\rho(2n-N-2)}{2\mu(\gamma+\rho)},\
\frac{3D_+}{\mu},\ \frac{3\rho d}{\mu\gamma}\right\}.
$$

Here $\rho$ bounds the edge surplus. In the modularity results it denotes resolution.

| Paper | Result | Proof in the repository |
| --- | --- | --- |
| Theorem 2.1 | The displayed bounds. A dense nonsingleton attains its mass bound exactly for $\mu=\gamma$ and an induced path with both weights $2\gamma$. | [Weighted mass](../LeidenQuality/Weighted.lean), [equality in each block and in the sum](../LeidenQuality/Equality.lean), [gain comparison](../LeidenQuality/Envelope.lean), [degree and sparsity](../LeidenQuality/Sparsity.lean), [binary bounds and equality witness](../LeidenQuality/Binary.lean). Lean compares to each labeling without division. |
| Example 2.2 | On a weighted square with weights in $[0,1]$ the ratio can be arbitrarily small at fixed resolution. | [Four.arbitrarily_bad](../LeidenQuality/Four.lean) proves stability and the comparison with positive column score. |
| Theorem 2.3 | $1/(1+3\gamma n)\le R(n,\gamma)\le\min\{1,4/(1+\gamma n)\}$, even on connected graphs. The numerator $4$ is sharp as $\gamma$ tends to one at $n=3$. | Lean proves the lower bound, [star grid](../LeidenQuality/Star.lean) and [finite size comparisons](../LeidenQuality/Padding.lean). The paper attaches leftover vertices, handles the double star and proves optimality of the constant. |
| Theorem 2.4 | The worst ratio has order $1/\Delta$ under maximum degree $\Delta\ge1$ and $\gamma/D$ under degeneracy $D\ge3$, uniformly over resolutions. | Lean proves the lower comparisons and [path and column estimates](../LeidenQuality/Extensions.lean). The paper constructs the incidence graphs and gives the deletion orders. |
| Theorem 2.5 | Testing singleton splits, adjacent-pair splits and transfers out of singleton blocks suffices for a ratio at least $2\gamma/((1+\gamma)\max(1,2\gamma)n)$. | [Local lower bound](../LeidenQuality/Lower.lean) and [cpm_ratio](../LeidenQuality/CPM.lean) start from the resulting cut and offer inequalities. |

For $\gamma\lfloor n^2/4\rfloor<1$ every separated, uniformly dense partition consists of the connected components and attains the optimum. The argument follows Theorem 2.3.

## Theorem B. Singleton starts

[Section 3](paper/sections/singletons.tex) uses $B$ centers with $L$ private leaves each, $r=\lceil1/\gamma\rceil-1$ and $h=r-\gamma r(r+1)/2$. In a uniform permutation the event that each center has at least $r$ earlier private leaves has probability $(1-r/(L+1))^B$. This is a sufficient event for the claimed stars. Other orders can also produce them.

| Paper | Result | Proof in the repository |
| --- | --- | --- |
| Lemma 3.1 | For symmetric weights, subset optimality survives every refinement quotient with inherited labels. | [SubsetOptimal.aggregate](../LeidenQuality/Aggregate.lean) preserves the outgoing-cut inequalities for arbitrary weights. [Quality.inheritance](verification.md#conventions-and-quantifiers) shows that every visit list under the outgoing offer rule leaves the inherited labels unchanged. |
| Theorem 3.2 | For a clique core on the favorable event, $H(P)=Bh$. If $(1-\gamma)(B-r)\ge2h$ then $H^*=(1-\gamma)\binom B2$. | Lean proves the [permutation identity](../LeidenQuality/Orders.lean), [queue recurrence and block bounds](../LeidenQuality/Leaves.lean) and [star stability](../LeidenQuality/Incidence.lean). The paper couples these to the actual queue and sums the optimum bound. |
| Corollary 3.3 | The expected ratio can tend to zero. For any fixed restart budget all ratios can be arbitrarily small with probability arbitrarily close to one. | The paper applies the event bound and a union bound, and derives $O_\gamma(\sqrt{\log n/n})$ for a uniform initial order. |
| Proposition 3.4 | For an arbitrary core $F$ the optimum is a maximization over core partitions with an explicit leaf bonus. For $L/B\to\infty$ the ratio tends to zero in probability exactly when $H_F^*/B\to\infty$. | Lean proves [bonus inequalities](../LeidenQuality/Extensions.lean). Allocation and the limit are on paper. |
| Section 3.3 | With private leaves first in the singleton priority order, $L=r$ suffices for ratio $\Theta_\gamma(1/n)$ on every initial order. | Paper argument for this specified tie rule. |
| [Theorem 4.1](paper/sections/connectivity.tex) | With minimum degree and connectivity tending to infinity, the ratio is $O_\gamma(\sqrt{\log n/n})$ for $\gamma\ge1/2$ and $O_\gamma((\log n)/\sqrt n)$ below $1/2$, with high probability. Only the latter uses independent uniform ties. | Lean proves [matching stability](../LeidenQuality/Matching.lean), [pool bounds](../LeidenQuality/Pools.lean) and [arrival implications](../LeidenQuality/Incidence.lean). The paper proves the probabilistic and connectivity arguments. |
| Lemma 4.2 | Stars with independent noncenters, $r$ leaves per center and at most two edges between stars are subset optimal, allowing additional singleton noncenters. | [Incidence](../LeidenQuality/Incidence.lean) checks the signed cuts and transfers under the graph hypotheses. |

## Theorem C. Insertions and regular graphs

In [Section 5](paper/sections/grids.tex) the grid has $b$ rows, $a$ columns and $t$ independent vertices per cell. Adjacency means that exactly one coordinate agrees. An insertion forms a new block from a selection. A transfer into an existing block amounts to including that target in the selection.

| Paper | Result | Proof in the repository |
| --- | --- | --- |
| Lemma 5.1 | A bilinear bound controls interactions by the sum of row variances. | [Grid.pair](../LeidenQuality/Grid.lean) and the summed inequality. |
| Theorem 5.2 | For $b\ge a\ge2$ and $1\le a\gamma<a$, columns are optimal for $t=1$ or $\gamma=1-1/a$. The optimum divided by the row score is $(b-1)/(a-1)$ or $1+(b-a)t/(a-1)$ respectively. The first improving column selection needs $2a$ rows. | [Gain formulas](../LeidenQuality/Examples.lean), [optimal labelings](../LeidenQuality/Realization.lean) and [selection bounds](../LeidenQuality/Traps.lean). The paper restricts the calculation to the rows touched by a move. |
| Corollary 5.3 | For any fixed source limit $K$, the worst ratio is $\Theta_\gamma(1/n)$. The additive CPM bound is asymptotically tight and the disagreement ratio unbounded. | `Quality.rook_grids` covers selections splitting at most one row. The paper treats general $K$, padding, strictness and the cost comparison using [the grid identities](../LeidenQuality/Moves.lean). |
| Corollary 5.4 | For $\gamma=1-1/a$ and $b=2a-1$ every insertion is nonimproving and the exact ratio is $1/(t+1)$. | `Quality.prism` proves the finite comparison and stability. The paper pads the order with isolated vertices. |
| Proposition 5.5 | Strict examples have vertex connectivity $\Omega_\gamma(n)$ at every sufficiently large order, and can be regular along the grid subsequence. | The paper proves the cycle and attachment construction. [Finite enumeration](../scripts/strict.py) tests the small strict grid. |
| End of Section 5 | Row edges of weight $w>1$ force the rows for every initial order when $\gamma a\ge1$. | [Offer and score inequalities](../LeidenQuality/Moves.lean) support the induction in the paper. |
| [Proposition 6.1](paper/sections/insertions.tex) | $H(Q)+H(P\wedge Q)\le2H(P)$ and the disagreement factor is at most two. A nonnegative intersection score with an optimum gives a half approximation. | [Signed meet, disagreement and overlap bounds](../LeidenQuality/Base.lean) for general matrices. |
| Lemma 6.2 | A uniformly dense block earns at least its positive discrepancy. | [Insertion.discrepancy](../LeidenQuality/Insertion.lean) proves the scalar implication. The paper identifies the graph quantities. |
| Theorem 6.3 | Outside $\{1-1/r:r\ge2\}$, the worst ratio is $\Omega_\gamma(n^{-2/3})$ below $1/2$ and $\Omega_\gamma(n^{-3/4})$ above it. | [Insertion.transfer](../LeidenQuality/Insertion.lean) bounds the effect of negative intersections. The [discrepancy theorems](prior-work.md#positive-discrepancy) and asymptotics enter on paper. |
| Theorem 6.4 | At every fixed resolution there are strictly stable examples of ratio $O_\gamma(n^{-1/2})$ and connectivity $\Omega_\gamma(n)$ for all sufficiently large $n$. | [Spectral and rounding estimates](../LeidenQuality/Insertion.lean) support the paper's affine construction, projections, attachments and connectivity proof. |
| [Theorem 7.1](paper/sections/modularity.tex) | For $0<\rho\le1$ the infimum of the subset optimal modularity ratio is $1-\rho$ even on connected simple regular graphs. | Lean proves the [separation floor](../LeidenQuality/Resolution.lean) and [regular cut and parameter bounds](../LeidenQuality/Regular.lean). The paper realizes the graphs and takes the limit. |

## Theorem D. Modularity from singletons

[Section 8](paper/sections/deterministic.tex) uses a grid with $a$ ordinary columns, $b$ rows and a hub in each row. Put $d=a+b-1$, $U=a(a+b)$ and $M=bU$. For the row partition $R$ and columns with the hubs grouped separately as $C$,

$$
Q_\rho(R)=\frac{a+1}{a+b}-\frac{\rho}{b},
\qquad Q_\rho^*\ge Q_\rho(C)\ge\frac{b-1}{a+b}-\frac{\rho}{a}.
$$

| Paper | Result | Proof in the repository |
| --- | --- | --- |
| Lemma 8.1 | A lower-degree hub in each clique forces the clique partition under the partial matching and positive weight hypotheses. | [Cells.first_phase](../LeidenQuality/Cells.lean) and [the visit induction](../LeidenQuality/Visits.lean). |
| Theorem 8.2 | The row stability interval is $[b/(a+b),aM/(d(U-d))]$. Its interior gives strict stability. Every covering list below the upper endpoint forces the rows. Connectivity is $a$ and diameter is three. | [Exact signs and visits](../LeidenQuality/Threshold.lean), [scores](../LeidenQuality/Deterministic.lean) and [survivor paths](../LeidenQuality/Extremal.lean). The paper gives the isolating cut and the matching diameter lower bound. |
| First local phase | At the upper endpoint each row leaves one ordinary singleton. For general $\rho$ the number attached to a hub equals the number of strictly positive successive offers. | The paper counts all possible terminal partitions. [Reachable state enumeration](../scripts/deterministic.py) tests the formula at ties. |
| Corollary 8.3 | For each fixed $\rho\ge1$ and $\varepsilon>0$, graphs of arbitrarily large connectivity force a positive ratio below $\varepsilon$ and additive loss above $1-\varepsilon$. Fixed width gives ratio $O_a(1/n)$ at resolution one. | [Resolution.deterministic](../LeidenQuality/Resolution.lean) constructs the maximizing labeling for $b=a^2$. `Quality.inheritance` handles refinement quotients. [Extremal](../LeidenQuality/Extremal.lean) contains the fixed-width bound. |
| Proposition 8.4 | At $\rho=1$ and $b\ge8a$ an optimum has intact ordinary columns and evenly distributed hubs. If $a$ divides $b$ its value is $(b-1+2/a)/(a+b)-1/a$. | [Extremal](../LeidenQuality/Extremal.lean) proves the pair, attachment, split and balanced-score estimates. The paper sums the profile bound and realizes the optimal assignment. |
| Theorem 8.5 | For $0<\rho<1$ every completed first iteration can be forced to give the same strictly stable rows, with score tending to $1-\rho$ and optimum tending to one. | [Cells](../LeidenQuality/Cells.lean) proves the first phase, stopping test and finite estimates. The cyclic construction, control of later levels and limit are on paper. |
| Corollary 8.6 | For $0<\rho\le1$, even the best run has sharp worst ratio $1-\rho$ and sharp additive loss $\rho$. | `Quality.floor_bounds` compares any separated partition with any labeling. The paper uses separation at completion and combines the constructions. |

[Open questions](paper/sections/questions.tex) concern favorable runs on regular graphs, uniform tie choices, the gap between insertion exponents and leading constants. [Appendix A](paper/sections/verification.tex) records the formal scope and the finite examples.
