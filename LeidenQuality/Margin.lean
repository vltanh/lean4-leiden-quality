module

public import LeidenQuality.CPM

@[expose] public section

/-! Weighted CPM with a gap above the resolution. The proof clips
the vertex surpluses before summing over weighted edge ends. -/
noncomputable section
open Finset
namespace Leiden
variable {V : Type}

/-- Sum a symmetric edge-end inequality, keeping multiplicities. -/
lemma edge_ends (C : Finset V) (A : V → V → ℝ) (y : V → ℝ) (μ : ℝ)
    (sym : ∀ u v, A u v = A v u)
    (pair : ∀ u ∈ C, ∀ v ∈ C, 2*μ*A u v ≤ (y u+y v)*A u v) :
    μ * (∑ u ∈ C, ∑ v ∈ C, A u v) ≤ ∑ u ∈ C, y u*(∑ v ∈ C, A u v) := by
  have h := sum_le_sum (s := C) fun u hu =>
    sum_le_sum (s := C) fun v hv => pair u hu v hv
  have e : (∑ u ∈ C, ∑ v ∈ C, y v * A u v) = ∑ u ∈ C, ∑ v ∈ C, y u * A u v := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sym j i]
  simp only [add_mul,sum_add_distrib] at h
  rw [e] at h
  simp only [← mul_sum] at h
  linarith

theorem clipped_lower (C : Finset V) (A : V → V → ℝ) (x : V → ℝ) {μ D : ℝ}
    (hD : 0 < D) (sym : ∀ u v, A u v = A v u)
    (pos : ∀ u v, 0 ≤ A u v)
    (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u)
    (gap : ∀ u ∈ C, μ ≤ D+x u)
    (two : ∀ u ∈ C, ∀ v ∈ C, 0 < A u v → 2*μ ≤ x u+x v) :
    μ*C.card ≤ 2*∑ u ∈ C, x u := by
  let y := fun u => min (x u) (D+μ)
  have hy : ∀ u ∈ C, ∀ v ∈ C, 2*μ*A u v ≤ (y u+y v)*A u v := by
    intro u hu v hv
    rcases (pos u v).eq_or_lt with h|h
    · simp [← h]
    apply mul_le_mul_of_nonneg_right _ h.le
    have h1 := gap u hu
    have h2 := gap v hv
    have h3 := two u hu v hv h
    unfold y
    rw [← sub_le_iff_le_add, le_min_iff]
    constructor
    · rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add, le_min_iff]
      constructor <;> linarith
    · rw [sub_le_iff_le_add, add_comm, ← sub_le_iff_le_add, le_min_iff]
      constructor <;> linarith
  have h1 := edge_ends C A y μ sym hy
  have h2 : (∑ u ∈ C, y u * ∑ v ∈ C, A u v) ≤
      (2*D+μ)*∑ u ∈ C, x u := by
    rw [mul_sum]
    refine sum_le_sum fun u hu => ?_
    rw [deg u hu]
    linarith [mul_le_mul_of_nonneg_right (show y u ≤ x u from min_le_left _ _) hD.le,
      mul_le_mul_of_nonneg_right (show y u ≤ D+μ from min_le_right _ _) (one u hu)]
  have h3 := h1.trans h2
  rw [sum_congr rfl deg, sum_add_distrib,sum_const,nsmul_eq_mul] at h3
  apply le_of_mul_le_mul_left _ hD
  linarith

variable [Fintype V] [DecidableEq V] {L : Type} [DecidableEq L] [Fintype L]

/-- The off-diagonal input is zero or at least g+μ. The diagonal
    must be zero. ρ is an upper bound on the positive surplus. -/
structure GapGraph (A : V → V → ℝ) (g μ ρ : ℝ) : Prop where
  pos : 0 < g
  gap : 0 < μ
  cap : μ ≤ ρ
  sym : ∀ u v, A u v = A v u
  diag : ∀ u, A u u = 0
  edge : ∀ u v, A u v = 0 ∨ (g+μ ≤ A u v ∧ A u v ≤ g+ρ)

variable {A : V → V → ℝ} {g μ ρ : ℝ}

omit [Fintype V] [DecidableEq V] in
lemma GapGraph.nonneg (h : GapGraph A g μ ρ) (u v : V) : 0 ≤ A u v := by
  rcases h.edge u v with e|e
  · exact e.ge
  · linarith [h.pos,h.gap,e.1]

omit [Fintype V] [DecidableEq V] in
lemma binary_gap (g : ℝ) (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) : GapGraph A g (1-g) (1-g) := by
  refine ⟨hg,by linarith,le_rfl,sym,diag,fun u v => ?_⟩
  rcases bin u v with e|e
  · exact Or.inl e
  · right; constructor <;> linarith

theorem margin_lower (h : GapGraph A g μ ρ) (p : V → L)
    (one : ∀ u, 0 ≤ surplus p (cpm A g) u)
    (two : ∀ u v, p u = p v → 0 < A u v →
      2*μ ≤ surplus p (cpm A g) u + surplus p (cpm A g) v) :
    μ*(∑ u, active p u) ≤ 2*score p (cpm A g) := by
  let x := surplus p (cpm A g)
  change _ ≤ 2*∑ u, x u
  rw [← sum_fiberwise univ p (active p), ← sum_fiberwise univ p x,mul_sum,mul_sum]
  refine sum_le_sum fun l _ => ?_
  let C := block p l
  change μ*(∑ u ∈ C, active p u) ≤ 2*∑ u ∈ C, x u
  have hm : ∀ u ∈ C, p u = l := fun u hu => (mem_filter.mp hu).2
  have ha : ∀ u ∈ C, active p u = if 2 ≤ C.card then 1 else 0 := by
    intro u hu; unfold active; rw [hm u hu]
  rw [sum_congr rfl ha]
  by_cases hk : 2 ≤ C.card
  · simp only [hk,ite_true,sum_const,nsmul_eq_mul,mul_one]
    let D := g*((C.card:ℝ)-1)
    have hD : 0 < D := mul_pos h.pos (by
      have : 2 ≤ (C.card:ℝ) := by exact_mod_cast hk
      linarith)
    have hd : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u := by
      intro u hu
      change _ = D+surplus p (cpm A g) u
      rw [degree_eq A p g u l hu]
      unfold D C; ring
    apply clipped_lower C A x hD h.sym h.nonneg (fun u _ => one u) hd
    · intro u hu
      rw [← hd u hu]
      have hpos : 0 < ∑ v ∈ C, A u v := by
        rw [hd u hu]; exact add_pos_of_pos_of_nonneg hD (one u)
      have he : ∃ v ∈ C, 0 < A u v := by
        by_contra hn
        exact hpos.not_ge (sum_nonpos fun v hv => le_of_not_gt fun he => hn ⟨v,hv,he⟩)
      obtain ⟨v,hv,he⟩ := he
      have hi := ((h.edge u v).resolve_left he.ne').1
      exact le_trans (by linarith [h.pos] : μ ≤ A u v)
        (single_le_sum (fun w _ => h.nonneg u w) hv)
    · exact fun u hu v hv => two u v ((hm u hu).trans (hm v hv).symm)
  · simp only [hk,ite_false,sum_const_zero,mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => one u)
end Leiden
