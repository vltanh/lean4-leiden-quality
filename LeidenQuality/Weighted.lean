module

public import LeidenQuality.Cuts

@[expose] public section

/-! A bound on block quality from the mass of vertices with a unique
internal neighbor and the weighted degrees of the remaining vertices. -/
noncomputable section
open Finset
namespace Leiden
section
variable {V L : Type} [Fintype V] [DecidableEq L]

def supportSize (p : V → L) := ∑ u, active p u

variable [DecidableEq V]

omit [Fintype V] in
lemma cpm_cut (A : V → V → ℝ) (g : ℝ) (S : Finset V) :
    cut (cpm A g) S S = cut A S S - g*S.card*((S.card:ℝ)-1) := by
  have he : ∀ u ∈ S, (∑ v ∈ S, cpm A g u v) = (∑ v ∈ S, A u v) - g*((S.card:ℝ)-1) := by
    intro u hu
    have h : ∀ v : V, (if u = v then (0:ℝ) else g) = g - if u = v then g else 0 := by
      intro v; split_ifs <;> simp
    simp only [cpm,h,sum_sub_distrib,sum_const,nsmul_eq_mul,sum_ite_eq,hu,ite_true]
    ring
  unfold cut
  rw [sum_congr rfl he,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

end

namespace Clipping

variable {V : Type} [DecidableEq V] {A : V → V → ℝ} {g μ ρ D : ℝ}
  {C : Finset V} {x : V → ℝ}

/-- The block cut inequality pays for clipping the vertices whose sole
internal neighbor is the center of the star. -/
lemma star_cost (h : GapGraph A g μ ρ)
    (penalty : D = g*((C.card:ℝ)-1))
    (dense : ∀ S ⊆ C, cut (cpm A g) S S ≤ ∑ v ∈ S, x v)
    (one : ∀ u ∈ C, 0 ≤ x u)
    {v : V} (hv : v ∈ C) {S : Finset V} (sub : S ⊆ C) (off : v ∉ S)
    (leaves : ∀ u ∈ S, A u v = D+x u ∧ g+μ ≤ D+x u) :
    ∑ u ∈ S, (μ-D/2-x u) ≤ max (x v-(μ+D/2)) 0 := by
  by_cases ne : S.Nonempty
  case neg => simp [not_nonempty_iff_eq_empty.mp ne]
  have lower : 2*(∑ u ∈ S, A u v) ≤ cut A (insert v S) (insert v S) := by
    have eq : (∑ u ∈ S, A v u) = ∑ u ∈ S, A u v :=
      sum_congr rfl fun u _ => h.sym v u
    have hn : 0 ≤ ∑ u ∈ S, ∑ w ∈ S, A u w :=
      sum_nonneg fun u _ => sum_nonneg fun w _ => h.nonneg u w
    simp only [cut, sum_insert off, sum_add_distrib, h.diag, eq]
    linarith
  rw [sum_congr rfl (fun u hu => (leaves u hu).1),sum_add_distrib,sum_const,nsmul_eq_mul] at lower
  have hs := dense (insert v S) (insert_subset hv sub)
  rw [cpm_cut, card_insert_of_notMem off, Nat.cast_add, Nat.cast_one, sum_insert off] at hs
  have hs1 : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr ne
  have hs2 : (S.card:ℝ)+1 ≤ C.card := by
    have := card_le_card (insert_subset hv sub)
    rw [card_insert_of_notMem off] at this
    exact_mod_cast this
  have nonneg : 0 ≤ ∑ u ∈ S, x u := sum_nonneg fun u hu => one u (sub hu)
  have bound : ((S.card:ℝ)+1)*(μ+g-D) ≤ 2*∑ u ∈ S, x u := by
    have sum := sum_le_sum (s:=S) (fun u hu => (leaves u hu).2)
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_const,nsmul_eq_mul] at sum
    rcases le_total (μ+g-D) 0 with hl|hl
    · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith) hl).trans (by linarith)
    linarith [mul_le_mul_of_nonneg_right hs1 hl]
  have rest : 0 ≤ ((S.card:ℝ)-1)*(3*D/2-((S.card:ℝ)+1)*g) := by
    rcases hs1.eq_or_lt with h1|h1
    · rw [← h1]; simp
    have hs3 : 2 ≤ (S.card:ℝ) := by
      have he : 1 < S.card := by exact_mod_cast h1
      exact_mod_cast Nat.succ_le_of_lt he
    apply mul_nonneg (by linarith)
    rw [penalty]
    linarith [mul_le_mul_of_nonneg_left hs2 h.pos.le, mul_le_mul_of_nonneg_left hs3 h.pos.le]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  apply le_trans _ (le_max_left _ _)
  linarith

/-- Below the lower clipping threshold the weighted degree is less than
twice the minimum edge weight. Its whole mass lies on a single edge. -/
lemma leaf (h : GapGraph A g μ ρ)
    (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (low : x u < μ-D/2) (edge : 0 < A u v) :
    A u v = D+x u ∧ g+μ ≤ D+x u := by
  have he := ((h.edge u v).resolve_left edge.ne').1
  suffices A u v = D+x u from ⟨this,he.trans_eq this⟩
  rw [← deg u hu]
  symm
  apply sum_eq_single_of_mem v hv
  intro w hw hn
  by_contra nz
  have hw' := ((h.edge u w).resolve_left nz).1
  have bound := sum_le_sum_of_subset_of_nonneg (insert_subset hw (singleton_subset_iff.mpr hv))
    (fun z _ _ => h.nonneg u z)
  rw [sum_pair hn,deg u hu] at bound
  linarith [one u hu,h.pos]

omit [DecidableEq V] in
lemma adjacent (hD : 0 < D)
    (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u)
    {u : V} (hu : u ∈ C) : ∃ v ∈ C, 0 < A u v := by
  by_contra hn
  have bound : (∑ v ∈ C, A u v) ≤ 0 :=
    sum_nonpos fun v hv => le_of_not_gt fun he => hn ⟨v,hv,he⟩
  rw [deg u hu] at bound
  linarith [one u hu]

/-- Total mass raised at the lower threshold is bounded by total mass
removed at the upper threshold. -/
lemma compensation (h : GapGraph A g μ ρ) (hD : 0 < D)
    (penalty : D = g*((C.card:ℝ)-1))
    (dense : ∀ S ⊆ C, cut (cpm A g) S S ≤ ∑ v ∈ S, x v)
    (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u) :
    ∑ u ∈ C, max (μ-D/2-x u) 0 ≤ ∑ v ∈ C, max (x v-(μ+D/2)) 0 := by
  let f := fun u v => if x u < μ-D/2 ∧ 0 < A u v then μ-D/2-x u else 0
  have positive : ∀ u v, 0 ≤ f u v := by
    intro u v
    unfold f; split
    next a => exact sub_nonneg.mpr a.1.le
    exact le_rfl
  calc
    _ ≤ ∑ u ∈ C, ∑ v ∈ C, f u v := by
      refine sum_le_sum fun u hu => ?_
      by_cases low : x u < μ-D/2
      · obtain ⟨v,hv,edge⟩ := adjacent hD one deg hu
        have he : max (μ-D/2-x u) 0 = f u v := by
          simp [f,low,edge,max_eq_left (sub_nonneg.mpr low.le)]
        exact he.trans_le (single_le_sum (fun w _ => positive u w) hv)
      rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt low))]
      exact sum_nonneg fun v _ => positive u v
    _ = ∑ v ∈ C, ∑ u ∈ C, f u v := sum_comm
    _ ≤ _ := by
      refine sum_le_sum fun v hv => ?_
      unfold f
      rw [← sum_filter]
      refine star_cost h penalty dense one hv (filter_subset _ _) ?_ ?_
      · simp [h.diag]
      intro u hu
      obtain ⟨hu',low,edge⟩ := mem_filter.mp hu
      exact leaf h one deg hu' hv low edge

/-- Clipping preserves the adjacent-pair inequalities and controls the
weighted sum of the vertex surpluses. -/
lemma exists_clip (h : GapGraph A g μ ρ) (hD : 0 < D)
    (penalty : D = g*((C.card:ℝ)-1))
    (dense : ∀ S ⊆ C, cut (cpm A g) S S ≤ ∑ v ∈ S, x v)
    (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u) :
    ∃ y : V → ℝ, (∑ u ∈ C, y u) ≤ ∑ u ∈ C, x u ∧
      (∀ u ∈ C, 0 ≤ y u ∧ y u ≤ μ+D/2) ∧
      (∀ u ∈ C, ∀ v ∈ C, 2*μ*A u v ≤ (y u+y v)*A u v) := by
  let y := fun u => min (μ+D/2) (max (μ-D/2) (x u))
  have hy : ∑ u ∈ C, y u ≤ ∑ u ∈ C, x u := by
    have identity : ∀ u, y u = x u + max (μ-D/2-x u) 0 - max (x u-(μ+D/2)) 0 := by
      intro u
      unfold y
      rcases le_total (x u) (μ-D/2) with le|le
      · rw [max_eq_left le, min_eq_right (by linarith),
          max_eq_left (sub_nonneg.mpr le), max_eq_right (by linarith)]
        ring
      rw [max_eq_right le, max_eq_right (sub_nonpos.mpr le)]
      rcases le_total (x u) (μ+D/2) with lt|lt
      · rw [min_eq_right lt,max_eq_right (sub_nonpos.mpr lt)]
        ring
      rw [min_eq_left lt,max_eq_left (sub_nonneg.mpr lt)]
      ring
    simp only [identity,sum_sub_distrib,sum_add_distrib]
    linarith [compensation h hD penalty dense one deg]
  have pair : ∀ u ∈ C, ∀ v ∈ C, 2*μ*A u v ≤ (y u+y v)*A u v := by
    intro u hu v hv
    rcases (h.nonneg u v).eq_or_lt with zero|edge
    · simp [← zero]
    apply mul_le_mul_of_nonneg_right _ edge.le
    have ne : u ≠ v := by intro e; subst v; simp [h.diag] at edge
    have hs := dense {u,v} (insert_subset hu (singleton_subset_iff.mpr hv))
    rw [cut,sum_pair ne,sum_pair ne,sum_pair ne,sum_pair ne] at hs
    simp only [cpm,h.diag,ite_true,ite_eq_right ne,ite_eq_right (Ne.symm ne),h.sym v u] at hs
    have weight := ((h.edge u v).resolve_left edge.ne').1
    have lower : ∀ u, μ-D/2 ≤ y u :=
      fun _ => le_min (by linarith) (le_max_left _ _)
    rcases le_total (μ+D/2) (max (μ-D/2) (x u)) with h1|h1
    · have e : y u = μ+D/2 := min_eq_left h1
      linarith [lower v]
    rcases le_total (μ+D/2) (max (μ-D/2) (x v)) with h2|h2
    · have e : y v = μ+D/2 := min_eq_left h2
      linarith [lower u]
    have eu : x u ≤ y u := le_min ((le_max_right _ _).trans h1) (le_max_right _ _)
    have ev : x v ≤ y v := le_min ((le_max_right _ _).trans h2) (le_max_right _ _)
    linarith
  refine ⟨y,hy,?_,pair⟩
  intro u hu
  exact ⟨le_min (by linarith [h.gap]) ((one u hu).trans (le_max_right _ _)), min_le_left _ _⟩

omit [DecidableEq V] in
lemma clip_bound {y : V → ℝ} (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u)
    (bounds : ∀ u ∈ C, 0 ≤ y u ∧ y u ≤ μ+D/2)
    {u : V} (hu : u ∈ C) :
    y u * (∑ v ∈ C, A u v) ≤ D*y u + (μ+D/2)*x u := by
  rw [deg u hu]
  linarith [mul_le_mul_of_nonneg_right (bounds u hu).2 (one u hu)]

/-- The clipped edge-end sum gives the block mass inequality. -/
lemma block_mass (h : GapGraph A g μ ρ) (hD : 0 < D)
    (penalty : D = g*((C.card:ℝ)-1))
    (dense : ∀ S ⊆ C, cut (cpm A g) S S ≤ ∑ v ∈ S, x v)
    (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u) :
    2*μ*C.card ≤ 3*∑ u ∈ C, x u := by
  obtain ⟨y,hy,bounds,pair⟩ := exists_clip h hD penalty dense one deg
  have he := edge_ends C A y μ h.sym pair
  have bound := sum_le_sum (s:=C) fun u hu => clip_bound one deg bounds hu
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at bound
  have h1 := he.trans bound
  rw [sum_congr rfl deg,sum_add_distrib,sum_const,nsmul_eq_mul] at h1
  apply le_of_mul_le_mul_left _ hD
  linarith [mul_le_mul_of_nonneg_left hy hD.le]

end Clipping

variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L] [Fintype L]
  {A : V → V → ℝ} {g μ ρ : ℝ} {p : V → L}

omit [Fintype L] in
lemma weighted_piece (h : GapGraph A g μ ρ) (hp : Dense p (cpm A g)) (i : L) :
    2*μ*(∑ u ∈ block p i, active p u) ≤ 3*cut (cpm A g) (block p i) (block p i) := by
  let x := surplus p (cpm A g)
  have one : ∀ u, 0 ≤ x u := by
    intro u
    have hs := hp (p u) {u} (singleton_subset_iff.mpr (mem_own p u))
    rw [cut,cut,sum_singleton,sum_singleton,sum_singleton,own] at hs
    simpa [cpm,h.diag] using hs
  let C := block p i
  have eqx : ∀ u ∈ C, (∑ v ∈ C, cpm A g u v) = x u := by
    intro u hu
    have hi : p u = i := (mem_filter.mp hu).2
    unfold C
    rw [← hi,own]
  rw [cut,sum_congr rfl eqx]
  have ha : ∀ u ∈ C, active p u = if 2 ≤ C.card then 1 else 0 := by
    intro u hu
    unfold active
    rw [(mem_filter.mp hu).2]
  rw [sum_congr rfl ha]
  by_cases hk : 2 ≤ C.card
  case neg =>
    simp only [hk,ite_false,sum_const_zero,mul_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg fun u _ => one u)
  simp only [hk,ite_true,sum_const,nsmul_eq_mul,mul_one]
  have hk' : 2 ≤ (C.card:ℝ) := by exact_mod_cast hk
  have hD : 0 < g*((C.card:ℝ)-1) := mul_pos h.pos (by linarith)
  refine Clipping.block_mass h hD rfl ?_ (fun u _ => one u) ?_
  · intro S sub
    exact (hp i S sub).trans_eq (sum_congr rfl fun u hu => eqx u (sub hu))
  intro u hu
  rw [degree_eq A p g u i hu]
  unfold C
  ring

/-- A uniformly dense partition earns at least μ/3 per vertex in a
nonsingleton block, in unordered-pair units. -/
theorem weighted_mass (h : GapGraph A g μ ρ) (hp : Dense p (cpm A g)) :
    2*μ*supportSize p ≤ 3*score p (cpm A g) := by
  rw [supportSize,← sum_fiberwise univ p (active p),score_fibres,mul_sum,mul_sum]
  exact sum_le_sum fun i _ => weighted_piece h hp i

end Leiden
