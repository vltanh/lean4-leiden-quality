module

public import LeidenQuality.Matching

@[expose] public section

/-! Four vertices suffice to rule out a margin-independent
    multiplicative bound, even when all edge weights are at most one. -/
noncomputable section
open Finset
namespace Leiden.Four
abbrev Vertex := Bool × Bool

def graph (g x y : ℝ) (u v : Vertex) :=
  if u = v then 0 else if u.1 = v.1 then g+x else if u.2 = v.2 then g+y else 0

lemma form (g x y : ℝ) (u v : Vertex) : cpm (graph g x y) g u v =
    if u = v then 0 else if u.1 = v.1 then x else if u.2 = v.2 then y else -g := by
  unfold cpm graph; split_ifs <;> ring

def row (u : Vertex) := u.1
def col (u : Vertex) := u.2

lemma fibres (i : Bool) : block row i = {(i,true),(i,false)} := by
  ext ⟨j,k⟩
  rw [block,mem_filter]
  cases k <;> simp [row]

lemma signed (g x y : ℝ) {i j : Bool} (h : i ≠ j) (k : Bool) :
    cpm (graph g x y) g (i,k) (j,true) + cpm (graph g x y) g (i,k) (j,false) = y-g := by
  cases k <;> simp [form,h] <;> ring

theorem stable (g x y : ℝ) (hx : 0 < x) (hy : y < g) :
    SubsetOptimal row (cpm (graph g x y) g) := by
  have hD : Dense row (cpm (graph g x y) g) := by
    intro i S hs
    rw [fibres] at hs ⊢
    rcases pair_cases hs with rfl|rfl|rfl|rfl <;>
      simp [cut,form,hx.le]
  refine ⟨hD,?_⟩
  intro i j h S hs
  apply le_trans _ (sub_nonneg.mpr (hD i S hs))
  rw [fibres j]
  refine sum_nonpos fun u hu => ?_
  have e : u.1 = i := in_label (p := row) (hs hu)
  rw [sum_pair (by simp),signed _ _ _ (e.trans_ne h)]
  linarith

theorem scores (g x y : ℝ) :
    score row (cpm (graph g x y) g) = 4*x ∧
    score col (cpm (graph g x y) g) = 4*y := by
  simp [score,total,keep,row,col,Fintype.sum_prod_type,form]
  constructor <;> ring

theorem arbitrarily_bad (g ε : ℝ) (hg : 0 < g) (hg1 : g < 1) (he : 0 < ε) :
    ∃ x y : ℝ, 0 < x ∧ x < y ∧ y < g ∧ g+y < 1 ∧
      SubsetOptimal row (cpm (graph g x y) g) ∧
      0 < score row (cpm (graph g x y) g) ∧
      score row (cpm (graph g x y) g) < ε*score col (cpm (graph g x y) g) := by
  let y := min g (1-g)/2
  have h0 : 0 < y := half_pos (lt_min hg (sub_pos.mpr hg1))
  have h1 : y < g := by unfold y; linarith [min_le_left g (1-g)]
  have h2 : g+y < 1 := by unfold y; linarith [min_le_right g (1-g)]
  let x := min y (ε*y)/2
  have hx : 0 < x := half_pos (lt_min h0 (mul_pos he h0))
  have hxy : x < y := by unfold x; linarith [min_le_left y (ε*y)]
  have h3 : x < ε*y := by unfold x; linarith [min_le_right y (ε*y),mul_pos he h0]
  refine ⟨x,y,hx,hxy,h1,h2,stable g x y hx h1,?_,?_⟩
  · rw [(scores g x y).1]; linarith
  · rw [(scores g x y).1,(scores g x y).2]; linarith
end Leiden.Four
