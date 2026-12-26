module

public import LeidenQuality.Base

@[expose] public section
noncomputable section
open Finset
namespace Leiden
variable {V L M : Type} [Fintype V] [DecidableEq L] [DecidableEq M]

omit [Fintype V] in
/-- Lower bound using only one-vertex and adjacent-pair cuts.
    x is the excess degree and D is any lower bound on minimum degree. -/
theorem local_lower (C : Finset V) (A : V → V → ℝ) (x : V → ℝ) (c D : ℝ)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1)
    (one : ∀ v ∈ C, 0 ≤ x v)
    (two : ∀ u ∈ C, ∀ v ∈ C, A u v = 1 → 2*c ≤ x u + x v)
    (deg : ∀ u ∈ C, D ≤ ∑ v ∈ C, A u v) (hc : 0 ≤ c) :
    c * min (C.card:ℝ) (2*D) ≤ ∑ v ∈ C, x v := by
  by_cases h : C.Nonempty
  · obtain ⟨u,hu,hm⟩ := exists_min_image C x h
    by_cases hx : c ≤ x u
    · calc
        _ ≤ c * (C.card:ℝ) := mul_le_mul_of_nonneg_left (min_le_left _ _) hc
        _ = ∑ _v ∈ C, c := by simp [mul_comm]
        _ ≤ _ := sum_le_sum fun v hv => hx.trans (hm v hv)
    have hh : ∑ v ∈ C, (x u + (2*(c-x u))*A u v) ≤ ∑ v ∈ C, x v := by
      refine sum_le_sum fun v hv => ?_
      rcases bin u v with e | e
      · simpa [e] using hm v hv
      · rw [e]; linarith [two u hu v hv e]
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hh
    let k := min (C.card:ℝ) (2*D)
    have h1 := mul_le_mul_of_nonneg_right (show k ≤ C.card from min_le_left _ _) (one u hu)
    have h2 := mul_le_mul_of_nonneg_right
      (show k ≤ 2*∑ v ∈ C, A u v from (min_le_right _ _).trans
        (mul_le_mul_of_nonneg_left (deg u hu) (by norm_num))) (sub_nonneg.mpr (le_of_not_ge hx))
    change c*k ≤ _
    linarith
  · rw [not_nonempty_iff_eq_empty.mp h]
    simp only [card_empty,Nat.cast_zero,sum_empty]
    exact mul_nonpos_of_nonneg_of_nonpos hc (min_le_left _ _)

def block (p : V → L) (l : L) := univ.filter (fun v => p v = l)
def active (p : V → L) (u : V) : ℝ := if 2 ≤ (block p (p u)).card then 1 else 0
def surplus (p : V → L) (W : V → V → ℝ) (u : V) := ∑ v, keep p W u v

lemma sum_lower [Fintype L] (p : V → L) (W A : V → V → ℝ) (g β : ℝ)
    (hg : g ≤ 1) (hβ : β ≤ 1) (bin : ∀ u v, A u v = 0 ∨ A u v = 1)
    (one : ∀ v, 0 ≤ surplus p W v)
    (two : ∀ u v, p u = p v → A u v = 1 → 2*(1-g) ≤ surplus p W u + surplus p W v)
    (hdeg : ∀ l, 2 ≤ (block p l).card → ∀ u ∈ block p l,
      β * ((block p l).card:ℝ) ≤ 2 * ∑ v ∈ block p l, A u v) :
    (1-g)*β*(∑ u, active p u) ≤ score p W := by
  change _ ≤ ∑ u, surplus p W u
  rw [← sum_fiberwise univ p (active p), ← sum_fiberwise univ p (surplus p W),mul_sum]
  refine sum_le_sum fun l _ => ?_
  let C := block p l
  change (1-g)*β*(∑ u ∈ C, active p u) ≤ ∑ u ∈ C, surplus p W u
  have hm : ∀ u ∈ C, p u = l := fun u hu => (mem_filter.mp hu).2
  have ha : ∀ u ∈ C, active p u = if 2 ≤ C.card then 1 else 0 := by
    intro u hu; unfold active; rw [hm u hu]
  rw [sum_congr rfl ha]
  by_cases hk : 2 ≤ C.card
  · simp only [hk,ite_true,sum_const,nsmul_eq_mul,mul_one]
    have hh := local_lower C A (surplus p W) (1-g) (β*C.card/2) bin
      (fun v _ => one v)
      (fun u hu v hv => two u v ((hm u hu).trans (hm v hv).symm))
      (fun u hu => by linarith [hdeg l hk u hu]) (sub_nonneg.mpr hg)
    rw [min_eq_right (by nlinarith [Nat.cast_nonneg (α := ℝ) C.card] :
      2 * (β * (C.card:ℝ) / 2) ≤ C.card)] at hh
    linarith
  · simp only [hk, ite_false, sum_const_zero, mul_zero]
    exact sum_nonneg fun u _ => one u

/-- Nonsingleton vertices can account for all edges, with a sharper
    bound from summing the target constraints on singleton vertices. -/
lemma edges (p : V → L) (A : V → V → ℝ) (g : ℝ)
    (sym : ∀ u v, A u v = A v u) (nonneg : ∀ u v, 0 ≤ A u v) (cap : ∀ u v, A u v ≤ 1)
    (sing : ∀ u, active p u = 0 → (∑ v, A u v) ≤ g*(∑ v, active p v)) :
    total A ≤ (∑ v, active p v)^2 +
      2*g*((Fintype.card V:ℝ)-(∑ v, active p v))*(∑ v, active p v) := by
  let B : V → V → ℝ := fun u v => (1-active p u)*A u v
  have hh : total A ≤ ∑ u, ∑ v, (active p u * active p v + B u v + B v u) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    unfold B
    rw [sym v u]
    unfold active at *
    split_ifs <;> linarith [cap u v, nonneg u v]
  have hb : total B ≤ ∑ u, (1-active p u)*(g*(∑ v, active p v)) := by
    refine sum_le_sum fun u _ => ?_
    unfold B
    rw [← mul_sum]
    by_cases hu : active p u = 0
    · simpa [hu] using sing u hu
    · have he : active p u = 1 := by unfold active at * ; split_ifs at * <;> simp_all
      simp [he]
  rw [← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul] at hb
  simp only [sum_add_distrib,← mul_sum,← sum_mul] at hh
  rw [sum_comm (f := fun u v => B v u)] at hh
  unfold total at *
  linarith

theorem ratio [Fintype L] (p : V → L) (q : V → M) (W A : V → V → ℝ) (g β : ℝ)
    (hg : g ≤ 1) (hβ : β ≤ 1) (h0 : 0 ≤ β)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1)
    (sym : ∀ u v, A u v = A v u)
    (cap : ∀ u v, W u v ≤ (1-g)*A u v)
    (one : ∀ v, 0 ≤ surplus p W v)
    (two : ∀ u v, p u = p v → A u v = 1 → 2*(1-g) ≤ surplus p W u + surplus p W v)
    (hdeg : ∀ l, 2 ≤ (block p l).card → ∀ u ∈ block p l,
      β * ((block p l).card:ℝ) ≤ 2 * ∑ v ∈ block p l, A u v)
    (sing : ∀ u, active p u = 0 → (∑ v, A u v) ≤ g*(∑ v, active p v)) :
    β * score q W ≤ max 1 (2*g) * (Fintype.card V:ℝ) * score p W := by
  have hl := sum_lower p W A g β hg hβ bin one two hdeg
  have hA : ∀ u v, 0 ≤ A u v := by intro u v; rcases bin u v with e | e <;> simp [e]
  have he := edges p A g sym hA (by intro u v; rcases bin u v with e | e <;> simp [e]) sing
  have hq : score q W ≤ (1-g)*total A := by
    unfold score total
    simp only [mul_sum]
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    unfold keep
    split_ifs
    · exact cap u v
    · exact mul_nonneg (sub_nonneg.mpr hg) (hA u v)
  let k := ∑ v, active p v
  let n : ℝ := Fintype.card V
  let C := max 1 (2*g)
  have hk : 0 ≤ k := by refine sum_nonneg fun v _ => ?_; unfold active; split <;> norm_num
  have hn : k ≤ n := by
    have h := sum_le_card_nsmul univ (active p) 1
      (by intro i _; unfold active; split <;> norm_num)
    simpa [k,n] using h
  have h1 : 1 ≤ C := le_max_left _ _
  have h2 : 2*g ≤ C := le_max_right _ _
  have em : total A ≤ C*n*k := by
    change total A ≤ k^2 + 2*g*(n-k)*k at he
    linarith [mul_le_mul_of_nonneg_right h1 (sq_nonneg k),
      mul_le_mul_of_nonneg_right h2 (mul_nonneg (sub_nonneg.mpr hn) hk)]
  change β * score q W ≤ C*n*score p W
  have h3 := mul_le_mul_of_nonneg_left
    (hq.trans (mul_le_mul_of_nonneg_left em (sub_nonneg.mpr hg))) h0
  have h4 := mul_le_mul_of_nonneg_left hl
    (show 0 ≤ C*n by exact mul_nonneg (by linarith) (hk.trans hn))
  change (1-g)*β*k ≤ _ at hl
  change C*n*((1-g)*β*k) ≤ _ at h4
  linarith
end Leiden
