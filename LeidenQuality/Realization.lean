module

public import LeidenQuality.Examples
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
/-! From actual vertex labellings to the grid estimates. A cell is a
    set of t independent twins. We count ordered adjacent pairs of
    cells with multiplicity, then subtract z times the distinct pairs. -/
noncomputable section
open Finset
namespace Leiden.Grid
variable {a b t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

def count (p : Fin b → Fin a → Fin t → L) (l : L) : Table b a :=
  fun i j => ∑ v, if p i j v = l then 1 else 0

theorem count_covers (p : Fin b → Fin a → Fin t → L) (i : Fin b) (j : Fin a) :
    ∑ l, count p l i j = t := by
  unfold count
  rw [sum_comm]; simp

omit [Fintype L] in
theorem count_bounds (p : Fin b → Fin a → Fin t → L) (l : L) (i : Fin b) (j : Fin a) :
    0 ≤ count p l i j ∧ count p l i j ≤ t := by
  unfold count
  constructor
  · exact sum_nonneg fun v _ => by split <;> norm_num
  · have e := sum_le_card_nsmul (univ : Finset (Fin t))
      (fun v => if p i j v = l then (1:ℝ) else 0) 1 (by intros; split <;> simp)
    simpa using e

omit [Fintype L] in
theorem count_binary (p : Fin b → Fin a → Fin 1 → L) (l : L) (i : Fin b) (j : Fin a) :
    count p l i j = 0 ∨ count p l i j = 1 := by
  unfold count; rw [show (univ : Finset (Fin 1)) = {0} by decide, sum_singleton]; split <;> simp

def adjacent (i k : Fin b) (j l : Fin a) : ℝ :=
  if i = k then (if j = l then 0 else 1) else (if j = l then 1 else 0)

def pairs (i k : Fin b) (x y : Row a) :=
  ∑ j, ∑ l, adjacent i k j l * x j * y l

lemma pairs_eq (i k : Fin b) (x y : Row a) :
    pairs i k x y = if i = k then mass x*mass y-dot x y else dot x y := by
  by_cases h : i = k
  · have e : ∀ j l, adjacent i k j l*x j*y l =
        x j*y l - if j = l then x j*y l else 0 := by
      intro j l; by_cases he : j = l <;> simp [adjacent,h,he]
    simp only [pairs,e,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,← mul_sum,← sum_mul,
      ite_eq_left h,mass,dot]
  · have e : ∀ j l, adjacent i k j l*x j*y l =
        if j = l then x j*y l else 0 := by
      intro j l; by_cases he : j = l <;> simp [adjacent,h,he]
    simp only [pairs,e,sum_ite_eq,mem_univ,ite_true,h,ite_false,dot]

theorem count_identity (z : ℝ) (X : Table b a) :
    value z X = a*(∑ i, ∑ k, pairs i k (X i) (X k)) - z*size X*(size X-1) := by
  have e : ∀ i k, (a:ℝ)*pairs i k (X i) (X k) - z*mass (X i)*mass (X k) =
      (if i = k then within z (X i) - z*mass (X i) else 0) +
      (if i = k then 0 else cross z (X i) (X k)) := by
    intro i k
    rw [pairs_eq]
    by_cases h : i = k
    · subst k; simp [within]; ring
    · simp [h,cross]
  have h := sum_congr (s₁ := univ) rfl (fun i _ =>
    sum_congr (s₁ := univ) rfl (fun k _ => e i k))
  simp only [sum_sub_distrib,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,
    ← mul_sum,← sum_mul] at h
  unfold value between size
  linarith

def objective (z : ℝ) (p : Fin b → Fin a → Fin t → L) := ∑ l, value z (count p l)
def cols (b a t : ℕ) := fun (_ : Fin b) (j : Fin a) (_ : Fin t) => j
def rows (b a t : ℕ) := fun (i : Fin b) (_ : Fin a) (_ : Fin t) => i

lemma cols_eq (z : ℝ) :
    objective z (cols b a t) = ∑ k : Fin a, value z (column b t k) := by
  have hh : ∀ k, count (cols b a t) k = column b t k := by
    intro k; funext i j
    by_cases h : j = k <;> simp [count,cols,column,h]
  simp only [objective,hh]

lemma isolated_row (z : ℝ) (k : Fin b) (x : Row a) :
    value z (fun i => if i = k then x else fun _ => 0) = within z x := by
  have he : ∀ i : Fin b, within z (if i = k then x else fun _ => 0) =
      if i = k then within z x else 0 := by
    intro i; by_cases h : i = k <;> simp [h,within,dot,mass]
  unfold value
  rw [show between z (fun i => if i = k then x else fun _ => 0) = 0 by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases h : i = k <;> by_cases hh : j = k <;> simp [h,hh,cross,dot,mass]]
  simp only [he,sum_ite_eq',mem_univ,ite_true,add_zero]

lemma rows_eq (z : ℝ) : objective z (rows b a t) = (b:ℝ)*within z (full a t) := by
  have hh : ∀ k, count (rows b a t) k =
      fun i => if i = k then full a t else fun _ => 0 := by
    intro k; funext i j
    by_cases h : i = k <;> simp [count,rows,full,h]
  simp only [objective,hh,isolated_row,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

theorem rook_optimal (p : Fin b → Fin a → Fin 1 → L) {z : ℝ}
    (ha : 1 < (a:ℝ)) (hz : 1 ≤ z) (hza : z ≤ (a:ℝ)) (hb : (a:ℝ) ≤ b) :
    objective z p ≤ objective z (cols b a 1) := by
  have e := partition_upper (count p) (1:ℕ) z _ (count_covers p)
    (fun l => rook_upper _ (count_binary p l) ha hz hza hb)
  rw [cols_eq]
  simp only [column_value,Nat.cast_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold objective
  simp only [Nat.cast_one] at e
  linarith

theorem prism_optimal (p : Fin b → Fin a → Fin t → L)
    (ha : 2 ≤ (a:ℝ)) (hb : (a:ℝ) ≤ b) :
    objective (a-1:ℝ) p ≤ objective (a-1:ℝ) (cols b a t) := by
  have e := partition_upper (count p) t (a-1:ℝ) _ (count_covers p)
    (fun l => prism_upper _ (fun i j => (count_bounds p l i j).1)
      (fun i j => (count_bounds p l i j).2) ha hb)
  rw [cols_eq]
  simp only [column_value,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold objective
  linarith

end Leiden.Grid
