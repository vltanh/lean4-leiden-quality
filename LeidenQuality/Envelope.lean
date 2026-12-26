module

public import LeidenQuality.Weighted

@[expose] public section
/-! A signed estimate for the reward recovered across old blocks. -/
noncomputable section
open Finset
namespace Leiden
variable {V L M : Type} [Fintype V] [DecidableEq L] [DecidableEq M]
variable {p : V → L} {W : V → V → ℝ}

def flag (p : V → L) (i : L) : ℝ := if 2 ≤ (block p i).card then 1 else 0

def mask (p : V → L) (i j : L) : ℝ :=
  if i = j then 0 else flag p i + flag p j - flag p i * flag p j

lemma mask_pos (p : V → L) (i j : L) : 0 ≤ mask p i j := by
  unfold mask flag
  split_ifs <;> norm_num

theorem mask_sum [Fintype L] (h : Separated p W) :
    (∑ u, ∑ v, mask p (p u) (p v)*W u v) ≤ 0 := by
  rw [← sum_fiberwise univ p (fun u => ∑ v, mask p (p u) (p v)*W u v)]
  refine sum_nonpos fun i _ => ?_
  have e : ∀ u, (∑ v, mask p (p u) (p v)*W u v) =
      ∑ j, ∑ v ∈ block p j, mask p (p u) (p v)*W u v :=
    fun u => (sum_fiberwise univ p _).symm
  simp_rw [e]
  rw [sum_comm]
  refine sum_nonpos fun j _ => ?_
  have he : (∑ u ∈ block p i, ∑ v ∈ block p j, mask p (p u) (p v)*W u v) =
      mask p i j * cut W (block p i) (block p j) := by
    simp only [cut,mul_sum]
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [(mem_filter.mp hu).2,(mem_filter.mp hv).2]
  rw [show univ.filter (fun u => p u = i) = block p i from rfl,he]
  by_cases hij : i = j
  · simp [mask,hij]
  · exact mul_nonpos_of_nonneg_of_nonpos (mask_pos p i j) (h i j hij)

def exposure (p : V → L) := ∑ u, ∑ v, mask p (p u) (p v)

lemma mask_eq (p : V → L) (u v : V) :
    mask p (p u) (p v) = active p u + active p v - active p u * active p v -
      (if p v = p u then active p u else 0) := by
  by_cases h : p u = p v
  · unfold mask flag active
    rw [h]
    split_ifs <;> simp_all
  · simp only [mask,ite_eq_right h,ite_eq_right (Ne.symm h),sub_zero]; rfl

theorem exposure_eq (p : V → L) :
    exposure p = 2*(Fintype.card V:ℝ)*supportSize p - supportSize p ^ 2 -
      ∑ u, ((block p (p u)).card:ℝ)*active p u := by
  have e : ∀ u, (∑ v, if p v = p u then active p u else 0) =
      ((block p (p u)).card:ℝ)*active p u := by
    intro u
    rw [← sum_filter, sum_const,nsmul_eq_mul]; rfl
  simp only [exposure,mask_eq,sum_sub_distrib,sum_add_distrib,e,← mul_sum,← sum_mul,
    sum_const,card_univ,nsmul_eq_mul,supportSize]
  ring

theorem exposure_bound (p : V → L) :
    exposure p ≤ (2*(Fintype.card V:ℝ) - supportSize p - 2)*supportSize p := by
  have h : 2*supportSize p ≤ ∑ u, ((block p (p u)).card:ℝ)*active p u := by
    unfold supportSize
    rw [mul_sum]
    refine sum_le_sum fun u _ => ?_
    unfold active
    split_ifs with e
    · simp only [mul_one]; exact_mod_cast e
    · simp
  rw [exposure_eq]
  linarith

variable [DecidableEq V] {g ρ : ℝ}

theorem envelope [Fintype L] [Fintype M] (hp : Dense p W) (hs : Separated p W)
    (q : V → M) (hg : 0 ≤ g) (hr : 0 ≤ ρ)
    (lo : ∀ u v, -g ≤ W u v) (hi : ∀ u v, W u v ≤ ρ) :
    (g+ρ)*(score q W - score p W) ≤ g*ρ*exposure p := by
  let z := fun u => (p u,q u)
  have hh : ∀ u v, (g+ρ)*(keep q W u v - keep z W u v) ≤
      g*ρ*mask p (p u) (p v) + ρ*(mask p (p u) (p v)*W u v) := by
    intro u v
    by_cases e : p u = p v
    · simp [keep,z,e,mask]
    have ew : (keep q W u v - keep z W u v) = if q u = q v then W u v else 0 := by
      simp [keep,z,e]
    rw [ew]
    have ha : mask p (p u) (p v) = 1 ∨ (active p u = 0 ∧ active p v = 0) := by
      rw [mask_eq,ite_eq_right (Ne.symm e)]
      rcases active_cases p u with h|h <;> rcases active_cases p v with k|k <;> norm_num [h,k]
    rcases ha with h|⟨h1,h2⟩
    · rw [h]
      split_ifs
      · linarith [mul_le_mul_of_nonneg_left (hi u v) hg]
      · linarith [mul_le_mul_of_nonneg_left (lo u v) hr]
    · rw [mask_eq,ite_eq_right (Ne.symm e),h1,h2]
      have hn : u ≠ v := fun h => e (congrArg p h)
      split_ifs
      · linarith [mul_nonpos_of_nonneg_of_nonpos (add_nonneg hg hr)
          (inactive_pair hs h1 h2 hn)]
      · simp
  have h := sum_le_sum (s := univ) fun u _ =>
    sum_le_sum (s := univ) fun v _ => hh u v
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum] at h
  have h0 := mul_nonpos_of_nonneg_of_nonpos hr (mask_sum hs)
  have h1 := mul_le_mul_of_nonneg_left (hp.refine_le q) (add_nonneg hg hr)
  unfold score total exposure
  unfold score total at h1
  unfold z at h
  linarith

variable {A : V → V → ℝ} {μ : ℝ}

omit [Fintype V] in
lemma GapGraph.range (h : GapGraph A g μ ρ) (u v : V) :
    -g ≤ cpm A g u v ∧ cpm A g u v ≤ ρ := by
  unfold cpm
  by_cases e : u = v
  · subst v; rw [h.diag,ite_eq_left rfl]; constructor <;> linarith [h.pos,h.cap,h.gap]
  rw [ite_eq_right e]
  rcases h.edge u v with he|he
  · constructor <;> linarith [h.pos,h.gap,h.cap]
  · constructor <;> linarith [he.1,he.2,h.pos,h.gap]

theorem weighted_ratio [Fintype L] [Fintype M] (h : GapGraph A g μ ρ)
    (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g)) (q : V → M) :
    2*μ*(g+ρ)*(score q (cpm A g)-score p (cpm A g)) ≤
    3*g*ρ*(2*(Fintype.card V:ℝ)-supportSize p-2)*score p (cpm A g) := by
  have hr := h.gap.le.trans h.cap
  have he := envelope hp hs q h.pos.le hr (fun u v => (h.range u v).1)
    (fun u v => (h.range u v).2)
  by_cases ht : 0 ≤ 2*(Fintype.card V:ℝ)-supportSize p-2
  · have h1 := mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_left (exposure_bound p) (mul_nonneg h.pos.le hr))) h.gap.le
    have h2 := mul_le_mul_of_nonneg_left (weighted_mass h hp)
      (mul_nonneg (mul_nonneg h.pos.le hr) ht)
    linarith
  · have h0 : 0 ≤ exposure p :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => mask_pos _ _ _
    have hneg : supportSize p ≤ 0 := le_of_not_gt fun hpos =>
      (not_lt_of_ge (h0.trans (exposure_bound p))) (mul_neg_of_neg_of_pos (lt_of_not_ge ht) hpos)
    have hb : ∀ u, active p u = 0 := by
      intro u
      rcases active_cases p u with e|e
      · exact e
      have hx : active p u ≤ supportSize p :=
        single_le_sum (fun v _ => by rcases active_cases p v with hh|hh <;> simp [hh]) (mem_univ u)
      linarith
    have hz : score p (cpm A g) = 0 := by
      change (∑ u, surplus p (cpm A g) u) = 0
      refine sum_eq_zero fun u _ => ?_
      rw [← own, inactive_singleton (hb u)]
      simp [cpm,h.diag]
    have hm : exposure p = 0 := by
      simp [exposure_eq,supportSize,hb]
    rw [hm] at he
    rw [hz] at he ⊢
    linarith [mul_le_mul_of_nonneg_left he h.gap.le]

theorem uniform_ratio [Fintype L] [Fintype M] (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : SubsetOptimal p (cpm A g)) (q : V → M) :
    score q (cpm A g) ≤ (1+3*g*(2*(Fintype.card V:ℝ)-supportSize p-2)/2)*score p (cpm A g) := by
  have hh := weighted_ratio (binary_gap g hg hg1 bin sym diag) hp.1 hp.separated q
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hg1)
  linarith

end Leiden
