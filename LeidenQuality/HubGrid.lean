module

public import LeidenQuality.Visits
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section

/-! An ordinary rook graph with one additional vertex in each row.
The extra vertices have no vertical edges. M is the sum of degrees.
The coefficient l is resolution divided by M, including on the diagonal. -/
noncomputable section
open Finset
namespace Leiden.HubGrid
variable {a b : ℕ}
abbrev Pt (a b : ℕ) := Fin b × Option (Fin a)
abbrev row : Pt a b → Fin b := Prod.fst
abbrev col : Pt a b → Option (Fin a) := Prod.snd
def hub (i : Fin b) : Pt a b := (i,none)
def D (a b : ℕ) : ℝ := (a:ℝ) + b - 1
def U (a b : ℕ) : ℝ := (a:ℝ) * (a+b)
def M (a b : ℕ) : ℝ := (b:ℝ) * U a b
def deg (x : Pt a b) : ℝ := if x.2 = none then a else D a b
def A (x y : Pt a b) : ℝ :=
  if x.1 = y.1 then (if x.2 = y.2 then 0 else 1)
  else if x.2 = y.2 ∧ x.2 ≠ none then 1 else 0
def W (l : ℝ) (x y : Pt a b) := A x y - l * deg x * deg y
def Q {L : Type} [DecidableEq L] (ρ : ℝ) (p : Pt a b → L) :=
  score p (W (ρ / M a b)) / M a b

theorem simple (a b : ℕ) :
    (∀ x y : Pt a b, A x y = 0 ∨ A x y = 1) ∧
    (∀ x y : Pt a b, A x y = A y x) ∧ (∀ x : Pt a b, A x x = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro x y; unfold A; split_ifs <;> simp
  · intro x y
    by_cases h : x.2 = y.2
    · simp [A,h,eq_comm (a:=x.1)]
    simp [A,h,Ne.symm h,eq_comm (a:=x.1)]
  · intro x; simp [A]

lemma symmetric (l : ℝ) (x y : Pt a b) : W l x y = W l y x := by
  unfold W
  rw [(simple a b).2.1 x y]
  ring

lemma sum_row (i : Fin b) (f : Pt a b → ℝ) :
    (∑ u ∈ block row i, f u) = ∑ j, f (i,j) := by
  rw [block, sum_filter, Fintype.sum_prod_type]
  simp only [row]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]

lemma sum_col (j : Option (Fin a)) (f : Pt a b → ℝ) :
    (∑ u ∈ block col j, f u) = ∑ i, f (i,j) := by
  rw [block, sum_filter, Fintype.sum_prod_type]
  simp only [col,sum_ite_eq',mem_univ,ite_true]

lemma one_less {I : Type} [Fintype I] [DecidableEq I] (i : I) :
    (∑ j : I, if i = j then (0:ℝ) else 1) = Fintype.card I - (1:ℝ) := by
  have he : ∀ j, (if i = j then (0:ℝ) else 1) = 1 - (if i = j then 1 else 0) := by
    intro j; split <;> norm_num
  simp [he,sum_sub_distrib]

lemma raw_row (x : Pt a b) (i : Fin b) :
    ∑ y ∈ block row i, A x y =
      if x.1 = i then (a:ℝ) else if x.2 = none then 0 else 1 := by
  rw [sum_row]
  by_cases he : x.1 = i
  · simp [A,he,one_less]
  by_cases hv : x.2 = none
  · simp [A,he,hv]
  simp [A,he,hv]

theorem degree (x : Pt a b) : ∑ y, A x y = deg x := by
  rw [← sum_fiberwise univ row]
  change (∑ i, ∑ y ∈ block row i, A x y) = _
  simp only [raw_row]
  by_cases hv : x.2 = none
  · simp [hv,deg]
  have e : ∀ i, (if x.1 = i then (a:ℝ) else 1) =
      1 + (if x.1 = i then (a:ℝ)-1 else 0) := by intro i; split <;> ring
  simp [hv,deg,e,sum_add_distrib,D]
  ring

lemma volume (a : ℕ) (i : Fin b) : ∑ y ∈ block (row (a:=a)) i, deg y = U a b := by
  rw [sum_row]
  simp [Fintype.sum_option,deg,U,D]

theorem mass (a b : ℕ) : total (A (a:=a) (b:=b)) = M a b := by
  simp only [total,degree]
  rw [← sum_fiberwise univ row]
  change (∑ i : Fin b, ∑ y ∈ block (row (a:=a)) i, deg y) = _
  simp [volume,M]

lemma signed_row (l : ℝ) (x : Pt a b) (i : Fin b) :
    ∑ y ∈ block row i, W l x y =
      (if x.1 = i then (a:ℝ) else if x.2 = none then 0 else 1) - l * deg x * U a b := by
  simp only [W,sum_sub_distrib,← mul_sum,raw_row,volume]

lemma signed_col (l : ℝ) (x : Pt a b) :
    ∑ y ∈ block col (col x), W l x y =
      (if x.2 = none then (0:ℝ) else (b:ℝ) - 1) - l * deg x * (b * deg x) := by
  rw [sum_col]
  simp only [W,sum_sub_distrib,← mul_sum]
  by_cases h : x.2 = none
  · simp [col,A,deg,h]
  simp [col,A,deg,h,one_less]

lemma score_sum {L : Type} [DecidableEq L] (p : Pt a b → L) (l : ℝ) :
    score p (W l) = ∑ x, ∑ y ∈ block p (p x), W l x y := by
  simp only [own]; rfl

lemma row_score (a b : ℕ) (l : ℝ) : score (row (a:=a) (b:=b)) (W l) =
    (b:ℝ) * (a * ((a:ℝ)+1) - l * U a b ^ 2) := by
  rw [score_sum]
  simp only [signed_row]
  simp [Fintype.sum_prod_type,Fintype.sum_option,deg,U,D]
  ring

lemma col_score (a b : ℕ) (l : ℝ) : score (col (a:=a) (b:=b)) (W l) =
    (b:ℝ) * a * (b-1:ℝ) - l * ((b*a:ℝ)^2 + a * (b * D a b)^2) := by
  rw [score_sum]
  simp [signed_col,Fintype.sum_prod_type,Fintype.sum_option,deg]
  ring

variable {l : ℝ}

structure Positive (a b : ℕ) (l : ℝ) : Prop where
  ha : 2 ≤ (a:ℝ)
  hb : 2 ≤ (b:ℝ)
  pos : 0 < l
  inner : l * D a b * D a b < 1

structure Window (a b : ℕ) (l : ℝ) : Prop extends Positive a b l where
  outer : 1 < l * D a b * U a b

lemma dbounds (hw : Positive a b l) (x : Pt a b) :
    0 < deg x ∧ deg x ≤ D a b := by
  unfold deg D
  split <;> constructor <;> linarith [hw.ha,hw.hb]

lemma inside (hw : Positive a b l) (x y : Pt a b) (h : row x = row y) (ne : x ≠ y) :
    0 < W l x y := by
  have hxy : x.2 ≠ y.2 := fun e => ne (Prod.ext h e)
  change x.1 = y.1 at h
  have h1 := dbounds hw x
  have h2 := dbounds hw y
  have le : l * deg x * deg y ≤ l * D a b * D a b :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1.2 hw.pos.le) h2.2 h2.1.le
      (mul_nonneg hw.pos.le (h1.1.le.trans h1.2))
  simp only [W,A,ite_eq_left h,ite_eq_right hxy]
  exact sub_pos.mpr (le.trans_lt hw.inner)

lemma outside (hw : Positive a b l) (x : Pt a b) (i : Fin b) (hi : row x ≠ i)
    (S : Finset (Pt a b)) (hs : ∀ y ∈ S, row y = i) :
    (x = hub (row x) → (∑ y ∈ S, W l x y) ≤ 0) ∧
    (x ≠ hub (row x) → (∑ y ∈ S, W l x y) < W l x (hub (row x))) := by
  have edge : ∀ y ∈ S, A x y = if y = (i,x.2) ∧ x.2 ≠ none then 1 else 0 := by
    intro y hy
    have hy' : y.1 = i := hs y hy
    have e : y = (i,x.2) ↔ x.2 = y.2 := ⟨fun h => by rw [h], fun h => Prod.ext hy' h.symm⟩
    change x.1 ≠ i at hi
    simp only [A,hy',ite_eq_right hi,e]
  have npos : ∀ y ∈ S, A x y = 0 → W l x y ≤ 0 := by
    intro y _ hy
    rw [W,hy]
    exact sub_nonpos.mpr (mul_pos (mul_pos hw.pos (dbounds hw x).1) (dbounds hw y).1).le
  constructor
  · intro hh
    have hn : x.2 = none := congrArg Prod.snd hh
    exact sum_nonpos fun y hy => npos y hy (by simp [edge y hy,hn])
  intro hh
  have hn : x.2 ≠ none := fun e => hh (Prod.ext rfl e)
  have bound : ∑ y ∈ S, W l x y ≤
      ∑ y ∈ S, if y = (i,x.2) then 1 - l * D a b * D a b else 0 := by
    refine sum_le_sum fun y hy => ?_
    by_cases he : y = (i,x.2)
    · rw [W,edge y hy]
      simp [he,deg,hn]
    rw [ite_eq_right he]
    exact npos y hy (by simp [edge y hy,he])
  apply lt_of_le_of_lt bound
  rw [sum_ite_eq']
  split
  · have lt : (a:ℝ) < D a b := by unfold D; linarith [hw.hb]
    simp [W,A,hub,row,deg,hn]
    exact mul_lt_mul_of_pos_left lt
      (mul_pos hw.pos (lt_of_le_of_lt (Nat.cast_nonneg _) lt))
  exact inside hw _ _ rfl hh

theorem favoured (hw : Positive a b l) : Local.Favoured (W l) (row (a:=a) (b:=b)) hub := by
  refine ⟨fun _ => rfl,inside hw,?_,?_,outside hw⟩
  · intro x y h ne hx hy
    have hn : x.2 ≠ none := fun e => hx (Prod.ext rfl e)
    have hm : y.2 ≠ none := fun e => hy (Prod.ext (Eq.symm h) e)
    have he : x.2 ≠ y.2 := fun e => ne (Prod.ext h e)
    have lt : (a:ℝ) < D a b := by unfold D; linarith [hw.hb]
    change x.1 = y.1 at h
    simp [W,A,hub,row,deg,hn,ite_eq_left h,ite_eq_right he,ite_eq_right hm]
    exact mul_lt_mul_of_pos_left lt
      (mul_pos hw.pos (lt_of_le_of_lt (Nat.cast_nonneg _) lt))
  · intro i x y hx hy hn hm
    have h1 : x.2 ≠ none := fun e => hn (Prod.ext hx e)
    have h2 : y.2 ≠ none := fun e => hm (Prod.ext hy e)
    change x.1 = i at hx
    change y.1 = i at hy
    simp [W,A,hub,deg,hx,hy,h1,h2,Ne.symm h1,Ne.symm h2]

theorem stable (hw : Window a b l) :
    Local.Strict (W l) (row (a:=a) (b:=b)) ∧ SubsetOptimal (row (a:=a) (b:=b)) (W l) := by
  apply Local.stable (favoured hw.toPositive)
  intro x i hi
  change x.1 ≠ i at hi
  rw [signed_row,ite_eq_right hi]
  have u : 0 < U a b := by unfold U; have ha := hw.ha; have hb := hw.hb; positivity
  split
  · exact sub_neg.mpr (mul_pos (mul_pos hw.pos (dbounds hw.toPositive x).1) u)
  next h => simp only [deg,ite_eq_right h]; exact sub_neg.mpr hw.outer

end Leiden.HubGrid
