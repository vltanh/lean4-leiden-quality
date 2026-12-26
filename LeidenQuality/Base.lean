module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Ordered pair sums are twice the usual quality. A partition is any
    finite labelling. Empty fibres have no effect. -/
noncomputable section
open Finset
namespace Leiden
variable {V L M : Type} [Fintype V] [DecidableEq L] [DecidableEq M]

def keep (p : V → L) (W : V → V → ℝ) (u v : V) : ℝ :=
  if p u = p v then W u v else 0

def total (W : V → V → ℝ) := ∑ u, ∑ v, W u v

def score (p : V → L) (W : V → V → ℝ) := total (keep p W)

def insertBlock (p : V → L) (q : V → M) (c : M) (v : V) : Option L :=
  if q v = c then none else some (p v)

def stable (p : V → L) (W : V → V → ℝ) :=
  ∀ S : V → Prop, ∀ [_d : DecidablePred S],
    score (fun v => if S v then none else some (p v)) W ≤ score p W

omit [Fintype V] in
lemma pairIdentity [Fintype M] (p : V → L) (q : V → M) (W : V → V → ℝ)
    (u v : V) :
    ∑ c, (keep (insertBlock p q c) W u v - keep p W u v) =
    keep q W u v + keep (fun x => (p x,q x)) W u v - 2 * keep p W u v := by
  let a := keep p W u v
  by_cases h : q u = q v
  · have e : ∀ c, keep (insertBlock p q c) W u v - keep p W u v =
        if q v = c then W u v - a else 0 := by
      intro c
      by_cases g : q v = c <;> simp [keep,insertBlock,h,g,a]
    simp_rw [e]
    simp [a,keep,h]
    split_ifs <;> ring
  · have e : ∀ c, keep (insertBlock p q c) W u v - keep p W u v =
        (if q u = c then -a else 0) + (if q v = c then -a else 0) := by
      intro c
      by_cases g : q u = c
      · subst c
        simp [keep,insertBlock,Ne.symm h,a]
      · by_cases k : q v = c <;> simp [keep,insertBlock,g,k,a]
    simp_rw [e]
    simp [sum_add_distrib,a,keep,h]
    split_ifs <;> ring

theorem meet_bound [Fintype M] (p : V → L) (q : V → M) (W : V → V → ℝ)
    (hp : stable p W) :
    score q W + score (fun v => (p v,q v)) W ≤ 2 * score p W := by
  have hh : ∑ c, (score (insertBlock p q c) W - score p W) ≤ 0 :=
    sum_nonpos fun c _ => sub_nonpos.mpr (hp (fun v => q v = c))
  unfold score total at *
  simp_rw [← sum_sub_distrib] at hh
  rw [sum_comm] at hh
  have e : ∀ u, ∑ c, ∑ v, (keep (insertBlock p q c) W u v - keep p W u v) =
      ∑ v, (keep q W u v + keep (fun v => (p v,q v)) W u v - 2 * keep p W u v) := by
    intro u
    rw [sum_comm]
    exact sum_congr rfl fun v _ => pairIdentity p q W u v
  simp_rw [e, sum_sub_distrib, sum_add_distrib, ← mul_sum] at hh
  linarith

theorem disagreement_bound [Fintype M] (p : V → L) (q : V → M) (W : V → V → ℝ)
    (hp : stable p W) :
    total (fun u v => max (W u v) 0) - score p W ≤
      2 * (total (fun u v => max (W u v) 0) - score q W) := by
  have h : score p W + score q W - score (fun v => (p v,q v)) W ≤
      total (fun u v => max (W u v) 0) := by
    unfold score total
    simp_rw [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    by_cases a : p u = p v <;> by_cases b : q u = q v <;>
      simp [keep,a,b]
  linarith [meet_bound p q W hp]

theorem overlap_guarantee [Fintype M] (p : V → L) (q : V → M) (W : V → V → ℝ)
    (hp : stable p W) (h : 0 ≤ score (fun v => (p v,q v)) W) :
    score q W ≤ 2 * score p W := by
  linarith [meet_bound p q W hp]

end Leiden
