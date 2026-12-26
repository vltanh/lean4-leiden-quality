module

public import LeidenQuality.Lower

@[expose] public section

/-! The graph is presented by a symmetric zero-diagonal 0/1 matrix.
    We only require the indicated necessary move inequalities. -/
noncomputable section
open Finset
namespace Leiden
variable {V L M : Type} [Fintype V] [DecidableEq V] [DecidableEq L] [DecidableEq M]

def cpm (A : V → V → ℝ) (g : ℝ) (u v : V) :=
  A u v - if u = v then 0 else g

lemma degree_eq (A : V → V → ℝ) (p : V → L) (g : ℝ) (u : V) (l : L)
    (hu : u ∈ block p l) :
    surplus p (cpm A g) u = (∑ v ∈ block p l, A u v) - g*((block p l).card-1:ℝ) := by
  have e : surplus p (cpm A g) u = ∑ v ∈ block p l, cpm A g u v := by
    have he : p u = l := (mem_filter.mp hu).2
    simp only [surplus,keep,he,block,sum_filter,eq_comm]
  rw [e]
  have h : ∀ v : V, (if u = v then (0:ℝ) else g) = g - if u = v then g else 0 := by
    intro v; split_ifs <;> simp
  simp only [cpm,h,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,hu,ite_true]
  ring

theorem cpm_ratio [Fintype L] (p : V → L) (q : V → M) (A : V → V → ℝ) (g : ℝ)
    (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1)
    (sym : ∀ u v, A u v = A v u) (diag : ∀ u, A u u = 0)
    (one : ∀ v, 0 ≤ surplus p (cpm A g) v)
    (two : ∀ u v, p u = p v → A u v = 1 →
      2*(1-g) ≤ surplus p (cpm A g) u + surplus p (cpm A g) v)
    (sing : ∀ u, active p u = 0 → ∀ l, (∑ v ∈ block p l, A u v) ≤
      g*(∑ v ∈ block p l, active p v)) :
    (2*g/(1+g)) * score q (cpm A g) ≤
      max 1 (2*g) * (Fintype.card V:ℝ) * score p (cpm A g) := by
  have hpos : 0 < 1+g := by linarith
  apply ratio p q _ A g _ hg1.le ((div_le_iff₀ hpos).mpr (by linarith))
    (by positivity) bin sym _ one two
  · intro l hk u hu
    have h := one u
    rw [degree_eq A p g u l hu] at h
    have h2 : 2 ≤ ((block p l).card:ℝ) := by exact_mod_cast hk
    have hp : 0 < ∑ v ∈ block p l, A u v := by nlinarith
    have he : ∃ v ∈ block p l, A u v = 1 := by
      by_contra hn
      have hh : ∀ v ∈ block p l, A u v = 0 := by
        intro v hv; exact (bin u v).resolve_right (fun he => hn ⟨v,hv,he⟩)
      rw [sum_eq_zero hh] at hp
      exact lt_irrefl _ hp
    obtain ⟨v,hv,he⟩ := he
    have hd : 1 ≤ ∑ w ∈ block p l, A u w := by
      rw [← he]
      exact single_le_sum (fun w _ => by rcases bin u w with h'|h' <;> simp [h']) hv
    rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith
  · intro u hu
    have h := sum_le_sum (s := univ) (fun l _ => sing u hu l)
    unfold block at h
    rw [← mul_sum,sum_fiberwise,sum_fiberwise] at h
    exact h
  · intro u v
    unfold cpm
    by_cases e : u = v
    · subst v; simp [diag]
    · rw [ite_eq_right e]
      rcases bin u v with h|h <;> rw [h] <;> linarith
end Leiden
