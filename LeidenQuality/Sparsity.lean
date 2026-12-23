import LeidenQuality.Envelope
noncomputable section
open Finset
namespace Leiden
variable {V L M : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
variable {p : V → L} {A : V → V → ℝ} {g μ ρ : ℝ}

def posWeight (W : V → V → ℝ) (u v : V) := max 0 (W u v)

omit [Fintype V] in
lemma GapGraph.sign (h : GapGraph A g μ ρ) (u v : V) :
    cpm A g u v = cpm A g v u := by
  by_cases e : u = v
  · rw [e]
  · simp only [cpm,if_neg e,if_neg (Ne.symm e),h.sym u v]

/-- In an optimal competitor block each rewarded edge must touch
    a vertex which was not alone in the stable solution. -/
theorem cover (h : GapGraph A g μ ρ) (hs : Separated p (cpm A g)) (S : Finset V) :
    cut (cpm A g) S S ≤
    2*∑ u ∈ S, active p u * (∑ v ∈ S, posWeight (cpm A g) u v) := by
  let W := cpm A g
  let f := fun u v => active p u * posWeight W u v
  have hh : cut W S S ≤ ∑ u ∈ S, ∑ v ∈ S, (f u v + f v u) := by
    refine sum_le_sum fun u _ => sum_le_sum fun v _ => ?_
    have he : W u v = W v u := h.sign _ _
    have h0 : u = v → W u v = 0 := by
      rintro rfl; simp [W,cpm,h.diag]
    unfold f posWeight
    rw [← he]
    rcases active_cases p u with hu|hu <;> rcases active_cases p v with hv|hv
    · simp only [hu,hv,zero_mul,add_zero]
      by_cases e : u = v
      · exact (h0 e).le
      · exact inactive_pair hs hu hv e
    all_goals
      rw [hu,hv]
      linarith [le_max_left (0:ℝ) (W u v),le_max_right (0:ℝ) (W u v)]
  simp only [sum_add_distrib] at hh
  rw [sum_comm (f := fun u v => f v u)] at hh
  unfold f W at hh
  simp only [← mul_sum] at hh
  linarith

theorem cover_bound [Fintype L] [Fintype M] [DecidableEq M] (h : GapGraph A g μ ρ)
    (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g)) (q : V → M)
    {D : ℝ} (hD : 0 ≤ D)
    (localCap : ∀ S : Finset V, 0 < cut (cpm A g) S S →
      ∀ u ∈ S, (∑ v ∈ S, posWeight (cpm A g) u v) ≤ D) :
    μ * score q (cpm A g) ≤ 4*D*score p (cpm A g) := by
  have ha : ∀ u, 0 ≤ active p u := by
    intro u; rcases active_cases p u with e|e <;> simp [e]
  have hh : score q (cpm A g) ≤ 2*D*supportSize p := by
    rw [score_fibres, supportSize, ← sum_fiberwise univ q (active p),mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases he : 0 < cut (cpm A g) (block q i) (block q i)
    · apply (cover h hs (block q i)).trans
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      rw [mul_sum]
      refine sum_le_sum fun u hu => ?_
      rw [mul_comm D]
      exact mul_le_mul_of_nonneg_left (localCap _ he u hu) (ha u)
    · exact (le_of_not_gt he).trans (mul_nonneg (mul_nonneg (by norm_num) hD)
        (sum_nonneg fun u _ => ha u))
  have h1 := mul_le_mul_of_nonneg_left hh h.gap.le
  have h2 := mul_le_mul_of_nonneg_left (hp.margin h) hD
  unfold supportSize at h1
  linarith

theorem degree_ratio [Fintype L] [Fintype M] [DecidableEq M] (h : GapGraph A g μ ρ)
    (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g)) (q : V → M)
    {D : ℝ} (hD : 0 ≤ D)
    (cap : ∀ u, (∑ v, posWeight (cpm A g) u v) ≤ D) :
    μ * score q (cpm A g) ≤ 4*D*score p (cpm A g) := by
  apply cover_bound h hp hs q hD
  intro S _ u _
  exact (sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (fun v _ _ => le_max_left (0:ℝ) (cpm A g u v))).trans (cap u)

omit [Fintype V] in
lemma cpm_cut (A : V → V → ℝ) (g : ℝ) (S : Finset V) :
    cut (cpm A g) S S = cut A S S - g*S.card*((S.card:ℝ)-1) := by
  have he : ∀ u ∈ S, (∑ v ∈ S, cpm A g u v) = (∑ v ∈ S, A u v) - g*((S.card:ℝ)-1) := by
    intro u hu
    have h : ∀ v : V, (if u = v then (0:ℝ) else g) = g - if u = v then g else 0 := by
      intro v; split_ifs <;> simp
    simp only [cpm,h,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,hu,if_true]
    ring
  unfold cut
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

/-- A size-independent bound via the largest induced average weighted degree. -/
theorem sparse_ratio [Fintype L] [Fintype M] [DecidableEq M] (h : GapGraph A g μ ρ)
    (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g)) (q : V → M)
    {D : ℝ} (hD : 0 ≤ D) (cap : ∀ S, cut A S S ≤ D*S.card) :
    μ * score q (cpm A g) ≤ 4*(ρ*D/g)*score p (cpm A g) := by
  have hr := h.gap.le.trans h.cap
  apply cover_bound h hp hs q (div_nonneg (mul_nonneg hr hD) h.pos.le)
  intro S hh u hu
  rw [cpm_cut] at hh
  have hk : 0 < (S.card:ℝ) := by exact_mod_cast card_pos.mpr ⟨u,hu⟩
  have hsize : g*((S.card:ℝ)-1) < D := by
    apply lt_of_mul_lt_mul_right _ hk.le
    linarith [cap S]
  have e : (∑ v ∈ S, posWeight (cpm A g) u v) ≤ ∑ v ∈ S, (ρ-if u = v then ρ else 0) := by
    refine sum_le_sum fun v _ => ?_
    by_cases he : u = v
    · subst v; simp [posWeight,cpm,h.diag]
    · rw [if_neg he,sub_zero]
      exact max_le hr (h.range u v).2
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,if_pos hu] at e
  apply e.trans
  rw [le_div_iff₀ h.pos]
  linarith [mul_le_mul_of_nonneg_left hsize.le hr]

end Leiden
