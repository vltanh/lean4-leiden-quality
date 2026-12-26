module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Approximation guarantees for Leiden community detection

A labeling represents its nonempty fibres. The signed score sums ordered
pairs, twice CPM quality. Density tests every split, separation tests
merges, and subset optimality tests transfers from a single block.
Insertion stability allows the new block to draw from any source.

For modularity the degree correction includes the diagonal. A visit stays
on a tie with its present block and otherwise uses a best improving label.
Zero is the offer of a fresh singleton. Runs may repeat vertices. Starting
with singleton labels, covering lists on the hub grid force the rows.
The split of a single ordinary vertex and a whole-row merge determine
the exact stability interval. Refinements inherit the row labels.
-/

@[expose] public section
noncomputable section
open Finset
namespace Leiden
variable {V I L J : Type} [Fintype V] [DecidableEq V] [DecidableEq L] [DecidableEq J]
def keep (p : V → L) (W : V → V → ℝ) (u v : V) : ℝ :=
  if p u = p v then W u v else 0
def total (W : V → V → ℝ) := ∑ u, ∑ v, W u v
def score (p : V → L) (W : V → V → ℝ) := total (keep p W)
def stable (p : V → L) (W : V → V → ℝ) :=
  ∀ S : V → Prop, ∀ [_d : DecidablePred S],
    score (fun v => if S v then none else some (p v)) W ≤ score p W
def block (p : V → L) (l : L) := univ.filter (fun v => p v = l)
def active (p : V → L) (u : V) : ℝ := if 2 ≤ (block p (p u)).card then 1 else 0
def cpm (A : V → V → ℝ) (g : ℝ) (u v : V) :=
  A u v - if u = v then 0 else g
def cut (W : V → V → ℝ) (S T : Finset V) := ∑ u ∈ S, ∑ v ∈ T, W u v
def Dense (p : V → L) (W : V → V → ℝ) :=
  ∀ i S, S ⊆ block p i → cut W S S ≤ cut W S (block p i)
def Separated (p : V → L) (W : V → V → ℝ) :=
  ∀ i j, i ≠ j → cut W (block p i) (block p j) ≤ 0
def SubsetOptimal (p : V → L) (W : V → V → ℝ) :=
  Dense p W ∧ ∀ i j, i ≠ j → ∀ S, S ⊆ block p i →
    cut W S (block p j) ≤ cut W S (block p i) - cut W S S
def supportSize (p : V → L) := ∑ u, active p u
def quotientWeight (W : V → V → ℝ) (r : V → J) (i j : J) :=
  cut W (block r i) (block r j)
structure GapGraph (A : V → V → ℝ) (g μ ρ : ℝ) : Prop where
  pos : 0 < g
  gap : 0 < μ
  cap : μ ≤ ρ
  sym : ∀ u v, A u v = A v u
  diag : ∀ u, A u u = 0
  edge : ∀ u v, A u v = 0 ∨ (g+μ ≤ A u v ∧ A u v ≤ g+ρ)
namespace Local
def offer (W : V → V → ℝ) (p : V → L) (u : V) (j : L) :=
  ∑ v ∈ (block p j).erase u, W u v
def Visit (W : V → V → ℝ) (p : V → L) (u : V) (q : V → L) : Prop :=
  (q = p ∧ 0 ≤ offer W p u (p u) ∧ ∀ j, offer W p u j ≤ offer W p u (p u)) ∨
  ∃ j, q = Function.update p u j ∧ offer W p u (p u) < offer W p u j ∧
    0 ≤ offer W p u j ∧ ∀ i, offer W p u i ≤ offer W p u j
inductive Run (W : V → V → ℝ) : (V → L) → List V → (V → L) → Prop
  | nil (p) : Run W p [] p
  | cons {p u q us z} (step : Visit W p u q) (tail : Run W q us z) :
      Run W p (u :: us) z
def Strict [DecidableEq I] (W : V → V → ℝ) (R : V → I) :=
  (∀ i S, S ⊆ block R i → S.Nonempty → S ≠ block R i →
     cut W S S < cut W S (block R i)) ∧
  (∀ i j, i ≠ j → ∀ S, S ⊆ block R i → S.Nonempty →
     cut W S (block R j) < cut W S (block R i) - cut W S S)
end Local
namespace Resolution
def degree (A : V → V → ℝ) (x : V) := ∑ y, A x y
def matrix (A : V → V → ℝ) (ρ : ℝ) (x y : V) :=
  A x y - ρ / total A * Resolution.degree A x * Resolution.degree A y
def quality (A : V → V → ℝ) (ρ : ℝ) (p : V → L) :=
  score p (matrix A ρ) / total A
end Resolution
namespace HubGrid
variable {a b : ℕ}
abbrev Pt (a b : ℕ) := Fin b × Option (Fin a)
abbrev row : Pt a b → Fin b := Prod.fst
def D (a b : ℕ) : ℝ := (a:ℝ) + b - 1
def U (a b : ℕ) : ℝ := (a:ℝ) * (a+b)
def A (x y : Pt a b) : ℝ :=
  if x.1 = y.1 then (if x.2 = y.2 then 0 else 1)
  else if x.2 = y.2 ∧ x.2 ≠ none then 1 else 0
def last (a b : ℕ) (l : ℝ) := (a : ℝ) - l * D a b * (U a b - D a b)
def merge (a b : ℕ) (l : ℝ) := (a : ℝ) - l * U a b ^ 2
end HubGrid
namespace Star
variable {a b : ℕ}
abbrev Pt (b a : ℕ) := Fin b × Fin a
abbrev row : Pt b a → Fin b := Prod.fst
abbrev col : Pt b a → Fin a := Prod.snd
def hub (o : Fin a) (u : Pt b a) : ℝ := if u.2 = o then 1 else 0
def adj (o : Fin a) (u v : Pt b a) : ℝ :=
  if u.1 = v.1 then hub o u + hub o v - 2*hub o u*hub o v
  else if u.2 = v.2 then 1 else 0
end Star
namespace Four
abbrev Vertex := Bool × Bool
def row (u : Vertex) := u.1
def col (u : Vertex) := u.2
def graph (g x y : ℝ) (u v : Vertex) :=
  if u = v then 0 else if u.1 = v.1 then g+x else if u.2 = v.2 then g+y else 0
end Four
namespace Leaves
variable {b m : ℕ}
abbrev Order (b m : ℕ) := (Fin b × Fin m) ≃ Fin (b*m)
def earlier (π : Order b m) (i : Fin b) (x : Fin m) :=
    univ.filter fun j => π (i,j) < π (i,x)
def rank (π : Order b m) (i : Fin b) (x : Fin m) : Fin m :=
  ⟨(earlier π i x).card, by
    have h : x ∉ earlier π i x := by simp [earlier]
    simpa using card_lt_univ_of_notMem h⟩
def favorable (r : ℕ) (π : Order b m) (c : Fin b → Fin m) : ℕ :=
    if ∀ i, r ≤ (rank π i (c i)).val then 1 else 0
end Leaves
namespace Grid
variable {a b t : ℕ} {K : Type} [Fintype K] [DecidableEq K]
abbrev Row (a : ℕ) := Fin a → ℝ
abbrev Table (b a : ℕ) := Fin b → Row a
def mass (x : Row a) := ∑ j, x j
def dot (x y : Row a) := ∑ j, x j * y j
def cross (z : ℝ) (x y : Row a) := (a:ℝ) * dot x y - z * mass x * mass y
def within (z : ℝ) (x : Row a) :=
  ((a:ℝ)-z) * mass x ^ 2 - (a:ℝ) * dot x x + z * mass x
def between (z : ℝ) (X : Table b a) :=
  ∑ i, ∑ j, if i = j then 0 else cross z (X i) (X j)
def value (z : ℝ) (X : Table b a) := (∑ i, within z (X i)) + between z X
def count (p : Fin b → Fin a → Fin t → K) (l : K) : Table b a :=
  fun i j => ∑ v, if p i j v = l then 1 else 0
def objective (z : ℝ) (p : Fin b → Fin a → Fin t → K) := ∑ l, value z (count p l)
def cols (b a t : ℕ) := fun (_ : Fin b) (j : Fin a) (_ : Fin t) => j
def rows (b a t : ℕ) := fun (i : Fin b) (_ : Fin a) (_ : Fin t) => i
abbrev Selection (b a t : ℕ) := Fin b → Fin a → Fin t → Bool
def insertRows (S : Selection b a t) (i : Fin b) (j : Fin a) (v : Fin t) :=
  if S i j v then none else some i
def sparseMove (S : Selection b a 1) (i : Fin b) :=
    ∀ j, j ≠ i → (∀ x v, S j x v = false) ∨ (∀ x v, S j x v = true)
end Grid
end Leiden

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
      ρ * ((∑ u ∈ block p i, Resolution.degree A u) / total A)^2) := by sorry

omit [DecidableEq V] [Fintype J] in
theorem floor_bounds {A : V → V → ℝ} {ρ : ℝ} {p : V → L}
    (hm : 0 < total A) (nonneg : ∀ x y, 0 ≤ A x y) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (sep : Separated p (matrix A ρ)) (q : V → J) :
    (1-ρ)*quality A ρ q ≤ quality A ρ p ∧ quality A ρ q - quality A ρ p ≤ ρ := by sorry

theorem simple (a b : ℕ) :
    (∀ x y : Pt a b, A x y = 0 ∨ A x y = 1) ∧
    (∀ x y : Pt a b, A x y = A y x) ∧ (∀ x : Pt a b, A x x = 0) := by sorry

theorem robust (S : Finset (Pt a b)) (hs : S.card < a) (x y : Pt a b) :
    ∃ u v : Pt a b, u ∉ S ∧ v ∉ S ∧
    (x = u ∨ A x u = 1) ∧ (u = v ∨ A u v = 1) ∧ (v = y ∨ A v y = 1) := by sorry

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
         1 - ε < quality A ρ q - quality A ρ z)) := by sorry

variable {l : ℝ} (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ)) (hl : 0 < l)
include ha hb hl

theorem stability_iff :
    (SubsetOptimal (row (a := a) (b := b)) (fun x y => A x y - l * Resolution.degree A x * Resolution.degree A y) ↔
      merge a b l ≤ 0 ∧ 0 ≤ last a b l) ∧
    (Local.Strict (fun x y => A x y - l * Resolution.degree A x * Resolution.degree A y) (row (a := a) (b := b)) ↔
      merge a b l < 0 ∧ 0 < last a b l) := by sorry

theorem covering (he : 0 < last a b l) (us : List (Pt a b)) :
    (∃ z, Local.Run (fun x y => A x y - l * Resolution.degree A x * Resolution.degree A y) id us z) ∧
    ((∀ u, u ∈ us) → ∀ z, Local.Run (fun x y => A x y - l * Resolution.degree A x * Resolution.degree A y) id us z →
      ∀ x y, z x = z y ↔ row x = row y) := by sorry
omit ha hb hl

omit [DecidableEq V] [Fintype L] in
theorem inheritance {B : V → V → ℝ} (hp : SubsetOptimal p B)
    (r : V → J) (c : J → L) (he : p = c ∘ r) :
    SubsetOptimal c (quotientWeight B r) ∧
    ∀ us z, Local.Run (quotientWeight B r) c us z → z = c := by sorry

end

/-! ## CPM bounds and examples -/
variable {A : V → V → ℝ}

theorem weighted_mass (h : GapGraph A g μ ρ) (hp : Dense p (cpm A g)) :
    2*μ*supportSize p ≤ 3*score p (cpm A g) := by sorry

omit [Fintype L] in
theorem weighted_equality (h : GapGraph A g μ ρ) (hp : Dense p (cpm A g)) (i : L)
    (hk : 2 ≤ (block p i).card) :
    2*μ*(block p i).card = 3*cut (cpm A g) (block p i) (block p i) ↔
    μ = g ∧ ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ block p i = {u,v,w} ∧
      A u v = 2*g ∧ A u w = 2*g ∧ A v w = 0 := by sorry

theorem weighted_ratio (h : GapGraph A g μ ρ)
    (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g)) (q : V → J) :
    2*μ*(g+ρ)*(score q (cpm A g)-score p (cpm A g)) ≤
    3*g*ρ*(2*(Fintype.card V:ℝ)-supportSize p-2)*score p (cpm A g) := by sorry

theorem binary_sharp :
    ∃ (A : Fin 3 → Fin 3 → ℝ) (p : Fin 3 → Unit),
      (∀ u v, A u v = 0 ∨ A u v = 1) ∧ (∀ u v, A u v = A v u) ∧
      (∀ u, A u u = 0) ∧ SubsetOptimal p (cpm A (1/2)) ∧
      supportSize p = 3 ∧ score p (cpm A (1/2)) = 1 := by sorry

theorem binary_ratio (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → J) :
    score q (cpm A g) ≤ (1+3*g*(2*(Fintype.card V:ℝ)-supportSize p-2)/2)*score p (cpm A g) := by sorry

theorem binary_degree (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → J) {D : ℝ} (hD : 0 ≤ D) (cap : ∀ u, (∑ v, A u v) ≤ D) :
    score q (cpm A g) ≤ 3*D*score p (cpm A g) := by sorry

theorem binary_sparse (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → J) {D : ℝ} (hD : 0 ≤ D) (cap : ∀ S, cut A S S ≤ D*S.card) :
    score q (cpm A g) ≤ 3*(D/g)*score p (cpm A g) := by sorry

theorem star_grids {g : ℝ} (hg : 0 < g) (hg1 : g < 1) (n : ℕ)
    {a b : ℕ} (ha : a = ⌈1/g⌉₊) (hb : b = n/a) (rows : 2 ≤ b) (size : a ≠ 2 ∨ b ≠ 2)
    (o : Fin a) :
    SubsetOptimal (Star.row (b := b)) (cpm (Star.adj o) g) ∧
    0 < score (Star.row (b := b)) (cpm (Star.adj o) g) ∧
    0 < score (Star.col (b := b)) (cpm (Star.adj o) g) ∧
    score (Star.row (b := b)) (cpm (Star.adj o) g) /
      score (Star.col (b := b)) (cpm (Star.adj o) g) ≤ 4/(1+g*n) := by sorry

section
open Four

theorem weighted_square (g ε : ℝ) (hg : 0 < g) (hg1 : g < 1) (he : 0 < ε) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < g ∧ g+y < 1 ∧
      SubsetOptimal row (cpm (graph g x y) g) ∧
      0 < score row (cpm (graph g x y) g) ∧
      score row (cpm (graph g x y) g) < ε*score col (cpm (graph g x y) g) := by sorry
end

/-! ## Initial ranks and insertions -/
open Leaves Grid

theorem order_count (c : Fin b → Fin (r+d)) :
    (r+d)^b * (∑ π, favorable r π c) = Fintype.card (Order b (r+d)) * d^b := by sorry

omit [DecidableEq V] [Fintype L] in
theorem meet_bound (p : V → L) (q : V → J) (W : V → V → ℝ)
    (hp : stable p W) :
    score q W + score (fun v => (p v,q v)) W ≤ 2 * score p W := by sorry

theorem rook_grids (g ε : ℝ) (hg : 0 < g) (hg1 : g < 1) (he : 0 < ε) :
    ∃ a b : ℕ, (1:ℝ) < a ∧ (a:ℝ) ≤ b ∧
      (∀ S : Selection b a 1, ∀ i, sparseMove S i →
        objective (g*a) (insertRows S) ≤ objective (g*a) (rows b a 1)) ∧
      (∀ p : Fin b → Fin a → Fin 1 → Fin (b*a),
        objective (g*a) p ≤ objective (g*a) (cols b a 1)) ∧
      0 < objective (g*a) (rows b a 1) ∧
      objective (g*a) (rows b a 1) < ε * objective (g*a) (cols b a 1) := by sorry

theorem prism (ha : 2 ≤ (a:ℝ)) (hb : (b:ℝ) = 2*a-1)
    (S : Selection b a t) (p : Fin b → Fin a → Fin t → L) :
    objective (a-1:ℝ) (insertRows S) ≤ objective (a-1:ℝ) (rows b a t) ∧
    objective (a-1:ℝ) p ≤ objective (a-1:ℝ) (cols b a t) ∧
    objective (a-1:ℝ) (cols b a t) = ((t:ℝ)+1)*objective (a-1:ℝ) (rows b a t) := by sorry

end Quality
