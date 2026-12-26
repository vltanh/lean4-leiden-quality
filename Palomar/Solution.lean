module

public import LeidenQuality

@[expose] public section
noncomputable section
open Finset

open Leiden
namespace Quality
variable {V L J : Type} [Fintype V] [DecidableEq V] [DecidableEq L] [DecidableEq J] [Fintype L] [Fintype J]
variable {a b t r d : ℕ} {g μ ρ : ℝ} {p : V → L}

/-! ## Degree-corrected modularity -/
section
open Resolution HubGrid

omit [DecidableEq V] in
theorem volume_formula (A : V → V → ℝ) (ρ : ℝ) (p : V → L) :
    quality A ρ p = ∑ i, (cut A (block p i) (block p i) / total A -
      ρ * ((∑ u ∈ block p i, Resolution.degree A u) / total A)^2) := by
  exact Resolution.normalization A ρ p

omit [DecidableEq V] [Fintype J] in
theorem floor_bounds {A : V → V → ℝ} {ρ : ℝ} {p : V → L}
    (hm : 0 < total A) (nonneg : ∀ x y, 0 ≤ A x y) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (sep : Separated p (matrix A ρ)) (q : V → J) :
    (1-ρ)*quality A ρ q ≤ quality A ρ p ∧ quality A ρ q - quality A ρ p ≤ ρ := by
  exact Resolution.guarantees hm nonneg hr hr' sep q

theorem simple (a b : ℕ) :
    (∀ x y : Pt a b, A x y = 0 ∨ A x y = 1) ∧
    (∀ x y : Pt a b, A x y = A y x) ∧ (∀ x : Pt a b, A x x = 0) := by
  exact HubGrid.simple a b

theorem robust (S : Finset (Pt a b)) (hs : S.card < a) (x y : Pt a b) :
    ∃ u v : Pt a b, u ∉ S ∧ v ∉ S ∧
    (x = u ∨ A x u = 1) ∧ (u = v ∨ A u v = 1) ∧ (v = y ∨ A v y = 1) := by
  exact HubGrid.robust S hs x y

theorem deterministic {ρ ε : ℝ} (hr : 1 ≤ ρ) (ep : 0 < ε) (N : ℕ) :
    ∃ (a : ℕ) (q : Pt a (a^2) → Pt a (a^2)), N < a ∧
      (∀ (K : Type) [DecidableEq K] (p : Pt a (a^2) → K),
        quality A ρ p ≤ quality A ρ q) ∧
      1 - ε < quality A ρ q ∧ quality A ρ q ≤ 1 ∧
      Local.Strict (matrix A ρ) (row (a:=a) (b:=a^2)) ∧
      (∀ us : List (Pt a (a^2)), (∃ z, Local.Run (matrix A ρ) id us z) ∧
        ((∀ u, u ∈ us) → ∀ z, Local.Run (matrix A ρ) id us z →
         (∀ x y, z x = z y ↔ row x = row y) ∧
         0 < quality A ρ z ∧ quality A ρ z / quality A ρ q < ε ∧
         1 - ε < quality A ρ q - quality A ρ z)) := by
  exact Resolution.deterministic hr ep N

variable {l : ℝ} (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ)) (hl : 0 < l)
include ha hb hl

theorem stability_iff :
    (SubsetOptimal (row (a := a) (b := b)) (fun x y => A x y - l * Resolution.degree A x * Resolution.degree A y) ↔
      merge a b l ≤ 0 ∧ 0 ≤ last a b l) ∧
    (Local.Strict (fun x y => A x y - l * Resolution.degree A x * Resolution.degree A y) (row (a := a) (b := b)) ↔
      merge a b l < 0 ∧ 0 < last a b l) := by
  simp only [Resolution.degree, HubGrid.degree]
  exact HubGrid.stability_iff ha hb hl

theorem covering (he : 0 < last a b l) (us : List (Pt a b)) :
    (∃ z, Local.Run (fun x y => A x y - l * Resolution.degree A x * Resolution.degree A y) id us z) ∧
    ((∀ u, u ∈ us) → ∀ z, Local.Run (fun x y => A x y - l * Resolution.degree A x * Resolution.degree A y) id us z →
      ∀ x y, z x = z y ↔ row x = row y) := by
  simp only [Resolution.degree, HubGrid.degree]
  exact HubGrid.covering ha hb hl he us
omit ha hb hl

omit [DecidableEq V] [Fintype L] in
theorem inheritance {B : V → V → ℝ} (hp : SubsetOptimal p B)
    (r : V → J) (c : J → L) (he : p = c ∘ r) :
    SubsetOptimal c (quotientWeight B r) ∧
    ∀ us z, Local.Run (quotientWeight B r) c us z → z = c := by
  have h := hp.aggregate r c he
  exact ⟨h,fun _ _ run => fixed_run h run⟩

end

/-! ## CPM bounds and examples -/
variable {A : V → V → ℝ}

theorem weighted_mass (h : GapGraph A g μ ρ) (hp : Dense p (cpm A g)) :
    2*μ*supportSize p ≤ 3*score p (cpm A g) := by
  exact Leiden.weighted_mass h hp

omit [Fintype L] in
theorem weighted_equality (h : GapGraph A g μ ρ) (hp : Dense p (cpm A g)) (i : L)
    (hk : 2 ≤ (block p i).card) :
    2*μ*(block p i).card = 3*cut (cpm A g) (block p i) (block p i) ↔
    μ = g ∧ ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ block p i = {u,v,w} ∧
      A u v = 2*g ∧ A u w = 2*g ∧ A v w = 0 := by
  exact Leiden.weighted_equality h hp i hk

theorem weighted_ratio (h : GapGraph A g μ ρ)
    (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g)) (q : V → J) :
    2*μ*(g+ρ)*(score q (cpm A g)-score p (cpm A g)) ≤
    3*g*ρ*(2*(Fintype.card V:ℝ)-supportSize p-2)*score p (cpm A g) := by
  exact Leiden.weighted_ratio h hp hs q

theorem binary_sharp :
    ∃ (A : Fin 3 → Fin 3 → ℝ) (p : Fin 3 → Unit),
      (∀ u v, A u v = 0 ∨ A u v = 1) ∧ (∀ u v, A u v = A v u) ∧
      (∀ u, A u u = 0) ∧ SubsetOptimal p (cpm A (1/2)) ∧
      supportSize p = 3 ∧ score p (cpm A (1/2)) = 1 := by
  exact Leiden.binary_sharp

theorem binary_ratio (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → J) :
    score q (cpm A g) ≤ (1+3*g*(2*(Fintype.card V:ℝ)-supportSize p-2)/2)*score p (cpm A g) := by
  exact Leiden.binary_ratio hg hg1 bin sym diag hp hs q

theorem binary_degree (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → J) {D : ℝ} (hD : 0 ≤ D) (cap : ∀ u, (∑ v, A u v) ≤ D) :
    score q (cpm A g) ≤ 3*D*score p (cpm A g) := by
  exact Leiden.binary_degree hg hg1 bin sym diag hp hs q hD cap

theorem binary_sparse (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → J) {D : ℝ} (hD : 0 ≤ D) (cap : ∀ S, cut A S S ≤ D*S.card) :
    score q (cpm A g) ≤ 3*(D/g)*score p (cpm A g) := by
  exact Leiden.binary_sparse hg hg1 bin sym diag hp hs q hD cap

theorem star_grids {g : ℝ} (hg : 0 < g) (hg1 : g < 1) (n : ℕ)
    {a b : ℕ} (ha : a = ⌈1/g⌉₊) (hb : b = n/a) (rows : 2 ≤ b) (size : a ≠ 2 ∨ b ≠ 2)
    (o : Fin a) :
    SubsetOptimal (Star.row (b := b)) (cpm (Star.adj o) g) ∧
    0 < score (Star.row (b := b)) (cpm (Star.adj o) g) ∧
    0 < score (Star.col (b := b)) (cpm (Star.adj o) g) ∧
    score (Star.row (b := b)) (cpm (Star.adj o) g) /
      score (Star.col (b := b)) (cpm (Star.adj o) g) ≤ 4/(1+g*n) := by
  exact Sharp.star_comparison hg hg1 n ha hb rows size o

section
open Four

theorem weighted_square (g ε : ℝ) (hg : 0 < g) (hg1 : g < 1) (he : 0 < ε) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < g ∧ g+y < 1 ∧
      SubsetOptimal row (cpm (graph g x y) g) ∧
      0 < score row (cpm (graph g x y) g) ∧
      score row (cpm (graph g x y) g) < ε*score col (cpm (graph g x y) g) := by
  exact Four.arbitrarily_bad g ε hg hg1 he
end

/-! ## Initial ranks and insertions -/
open Leaves Grid

theorem order_count (c : Fin b → Fin (r+d)) :
    (r+d)^b * (∑ π, favorable r π c) = Fintype.card (Order b (r+d)) * d^b := by
  exact Leaves.order_count c

omit [DecidableEq V] [Fintype L] in
theorem meet_bound (p : V → L) (q : V → J) (W : V → V → ℝ)
    (hp : stable p W) :
    score q W + score (fun v => (p v,q v)) W ≤ 2 * score p W := by
  exact Leiden.meet_bound p q W hp

theorem rook_grids (g ε : ℝ) (hg : 0 < g) (hg1 : g < 1) (he : 0 < ε) :
    ∃ a b : ℕ, (1:ℝ) < a ∧ (a:ℝ) ≤ b ∧
      (∀ S : Selection b a 1, ∀ i, sparseMove S i →
        objective (g*a) (insertRows S) ≤ objective (g*a) (rows b a 1)) ∧
      (∀ p : Fin b → Fin a → Fin 1 → Fin (b*a),
        objective (g*a) p ≤ objective (g*a) (cols b a 1)) ∧
      0 < objective (g*a) (rows b a 1) ∧
      objective (g*a) (rows b a 1) < ε * objective (g*a) (cols b a 1) := by
  exact Grid.no_factor g ε hg hg1 he

theorem prism (ha : 2 ≤ (a:ℝ)) (hb : (b:ℝ) = 2*a-1)
    (S : Selection b a t) (p : Fin b → Fin a → Fin t → L) :
    objective (a-1:ℝ) (insertRows S) ≤ objective (a-1:ℝ) (rows b a t) ∧
    objective (a-1:ℝ) p ≤ objective (a-1:ℝ) (cols b a t) ∧
    objective (a-1:ℝ) (cols b a t) = ((t:ℝ)+1)*objective (a-1:ℝ) (rows b a t) := by
  exact ⟨no_insertion ha hb.le S, prism_optimal p ha (by linarith), prism_gap hb⟩

end Quality
