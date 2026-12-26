module

public import LeidenQuality.Binary

@[expose] public section

/-! The equality case of the weighted block mass inequality. -/
noncomputable section
open Finset
namespace Leiden
namespace Clipping

variable {V : Type} {A : V → V → ℝ} {g μ ρ D : ℝ} {C : Finset V} {x y : V → ℝ}

/-- Equality in the weighted edge-end sum forces equality on every edge. -/
lemma tight_edges (sym : ∀ u v, A u v = A v u)
    (pair : ∀ u ∈ C, ∀ v ∈ C, 2*μ*A u v ≤ (y u+y v)*A u v)
    (eq : μ * (∑ u ∈ C, ∑ v ∈ C, A u v) = ∑ u ∈ C, y u*(∑ v ∈ C, A u v))
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (edge : 0 < A u v) :
    y u+y v = 2*μ := by
  have e : (∑ i ∈ C, ∑ j ∈ C, y j * A i j) = ∑ i ∈ C, ∑ j ∈ C, y i * A i j := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [sym j i]
  have total : (∑ i ∈ C, ∑ j ∈ C, 2*μ*A i j) = ∑ i ∈ C, ∑ j ∈ C, (y i+y j)*A i j := by
    simp only [add_mul,sum_add_distrib]
    rw [e]
    simp only [← mul_sum]
    linarith
  have row := (sum_eq_sum_iff_of_le
    (fun i hi => sum_le_sum (fun j hj => pair i hi j hj))).mp total u hu
  exact mul_right_cancel₀ edge.ne' ((sum_eq_sum_iff_of_le (pair u hu)).mp row v hv).symm

/-- A vertex with positive surplus has clipped value equal to the upper
threshold. Its neighbors have zero surplus. -/
lemma tight_neighbors [DecidableEq V] (h : GapGraph A g μ ρ) (hD : 0 < D)
    (penalty : D = g*((C.card:ℝ)-1))
    (dense : ∀ S ⊆ C, cut (cpm A g) S S ≤ ∑ v ∈ S, x v)
    (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u)
    (eq : 2*μ*C.card = 3*∑ u ∈ C, x u)
    {u v : V} (hu : u ∈ C) (hv : v ∈ C) (pos : 0 < x u) (edge : 0 < A u v) :
    x v = 0 ∧ D ≤ 2*μ := by
  obtain ⟨y,hy,bounds,pair⟩ := exists_clip h hD penalty dense one deg
  have he := edge_ends C A y μ h.sym pair
  have bound := sum_le_sum (s:=C) fun w hw => clip_bound one deg bounds hw
  have chain : μ * (∑ i ∈ C, ∑ j ∈ C, A i j) =
      ∑ i ∈ C, (D*y i + (μ+D/2)*x i) := by
    apply le_antisymm (he.trans bound)
    rw [sum_congr rfl deg,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum,← mul_sum]
    linarith [mul_le_mul_of_nonneg_left hy hD.le,congrArg (D * ·) eq]
  have tight := le_antisymm he (bound.trans_eq chain.symm)
  have saturated : ∀ w ∈ C, 0 < x w → y w = μ+D/2 := by
    intro w hw hw'
    have localEq := (sum_eq_sum_iff_of_le (fun i hi => clip_bound one deg bounds hi)).mp
      (tight.symm.trans chain) w hw
    rw [deg w hw] at localEq
    apply mul_right_cancel₀ hw'.ne'
    linarith
  have pu := saturated u hu pos
  have pe := tight_edges h.sym pair tight hu hv edge
  constructor
  · symm
    apply eq_of_le_of_not_lt (one v hv)
    intro pv
    linarith [saturated v hv pv]
  linarith [(bounds v hv).1]

lemma unique_neighbor [DecidableEq V] (h : GapGraph A g μ ρ)
    {u v : V} (hu : u ∈ C) (edge : 0 < A u v)
    (low : (∑ w ∈ C, A v w) ≤ 2*μ) {w : V} (hw : w ∈ C) (hn : w ≠ u) :
    A v w = 0 := by
  by_contra nz
  have lower := ((h.edge v w).resolve_left nz).1
  have upper := ((h.edge u v).resolve_left edge.ne').1
  have bound := sum_le_sum_of_subset_of_nonneg (insert_subset hw (singleton_subset_iff.mpr hu))
    (fun z _ _ => h.nonneg v z)
  rw [sum_pair hn,h.sym v u] at bound
  linarith [h.pos]

/-- A connected block whose neighbors of u all have degree at most 2μ
is a star centered at u. -/
lemma star [DecidableEq V] (h : GapGraph A g μ ρ)
    (cross : ∀ S ⊆ C, S.Nonempty → S ≠ C → ∃ v ∈ S, ∃ w ∈ C \ S, 0 < A v w)
    {u : V} (hu : u ∈ C)
    (low : ∀ v ∈ C, 0 < A u v → (∑ w ∈ C, A v w) ≤ 2*μ) :
    ∀ v ∈ C, v ≠ u → 0 < A u v := by
  let S := C.filter fun v => v = u ∨ 0 < A u v
  have mem : u ∈ S := mem_filter.mpr ⟨hu,.inl rfl⟩
  have all : S = C := by
    by_contra proper
    obtain ⟨v,hv,w,hw,edge⟩ := cross S (filter_subset _ _) ⟨u,mem⟩ proper
    obtain ⟨hw',out⟩ := mem_sdiff.mp hw
    obtain ⟨hv',rfl|hv''⟩ := mem_filter.mp hv
    · exact out (mem_filter.mpr ⟨hw',.inr edge⟩)
    have hn : w ≠ u := by intro e; subst w; exact out mem
    exact edge.ne' (unique_neighbor h hu hv'' (low v hv' hv'') hw' hn)
  intro v hv hn
  have hv' : v ∈ S := all.symm ▸ hv
  exact (mem_filter.mp hv').2.resolve_left hn

lemma star_size {k : ℕ} (hk : 2 ≤ k) (hm : 0 < μ)
    (penalty : D = g*((k:ℝ)-1)) (cap : g+μ ≤ D)
    (eq : 2*μ*k = 3*(((k:ℝ)-2)*D)) :
    k = 3 ∧ μ = g := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have lo : 3 ≤ k := by
    rcases hk.eq_or_lt with h|h
    · rw [← h] at eq
      norm_num at eq
      linarith
    exact h
  have hi : (k:ℝ) ≤ 3 := by
    apply le_of_mul_le_mul_left _ hm
    have h1 := mul_le_mul_of_nonneg_right cap (show 0 ≤ (k:ℝ)-1 by linarith)
    linarith
  have three := le_antisymm (show k ≤ 3 by exact_mod_cast hi) lo
  refine ⟨three,?_⟩
  rw [three] at eq penalty
  norm_num at eq penalty
  linarith

lemma classify [DecidableEq V] (h : GapGraph A g μ ρ) (hk : 2 ≤ C.card)
    (penalty : D = g*((C.card:ℝ)-1))
    (dense : ∀ S ⊆ C, cut (cpm A g) S S ≤ ∑ v ∈ S, x v)
    (one : ∀ u ∈ C, 0 ≤ x u)
    (deg : ∀ u ∈ C, (∑ v ∈ C, A u v) = D+x u)
    (cross : ∀ S ⊆ C, S.Nonempty → S ≠ C → ∃ v ∈ S, ∃ w ∈ C \ S, 0 < A v w)
    (eq : 2*μ*C.card = 3*∑ u ∈ C, x u) :
    μ = g ∧ ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ C = {u,v,w} ∧
      A u v = 2*g ∧ A u w = 2*g ∧ A v w = 0 := by
  have hk' : 2 ≤ (C.card:ℝ) := by exact_mod_cast hk
  have hD : 0 < D := penalty.symm ▸ mul_pos h.pos (by linarith : 0 < (C.card:ℝ)-1)
  have ex : ∃ u ∈ C, 0 < x u := by
    by_contra hn
    have bound : (∑ u ∈ C, x u) ≤ 0 :=
      sum_nonpos fun u hu => le_of_not_gt fun he => hn ⟨u,hu,he⟩
    linarith [mul_pos h.gap (by linarith : 0 < (C.card:ℝ))]
  obtain ⟨u,hu,pos⟩ := ex
  have tight : ∀ v ∈ C, 0 < A u v → x v = 0 ∧ D ≤ 2*μ :=
    fun _ hv e => tight_neighbors h hD penalty dense one deg eq hu hv pos e
  have low : ∀ v ∈ C, 0 < A u v → (∑ w ∈ C, A v w) ≤ 2*μ := by
    intro v hv e
    obtain ⟨zero,small⟩ := tight v hv e
    rw [deg v hv,zero,add_zero]
    exact small
  have edges := star h cross hu low
  have leafData : ∀ v ∈ C.erase u, A u v = D ∧ x v = 0 := by
    intro v hv
    obtain ⟨hne,hv'⟩ := mem_erase.mp hv
    have edge := edges v hv' hne
    have zero := (tight v hv' edge).1
    refine ⟨?_,zero⟩
    have mass := deg v hv'
    rw [zero,add_zero,sum_eq_single_of_mem u hu] at mass
    · exact (h.sym u v).trans mass
    · exact fun _ hw hn => unique_neighbor h hu edge (low v hv' edge) hw hn
  have equ : (∑ v ∈ C, x v) = ((C.card:ℝ)-2)*D := by
    have mass := deg u hu
    rw [← sum_erase_add _ _ hu,h.diag,
      sum_eq_card_nsmul (fun v hv => (leafData v hv).1),nsmul_eq_mul,
      card_erase_of_mem hu,Nat.cast_sub (by omega),Nat.cast_one] at mass
    rw [← sum_erase_add _ _ hu,sum_eq_zero (fun v hv => (leafData v hv).2)]
    linarith
  obtain ⟨z,hz,edge⟩ := adjacent hD one deg hu
  have nz : z ≠ u := by intro e; subst z; simp [h.diag] at edge
  have cap : g+μ ≤ D :=
    ((h.edge u z).resolve_left edge.ne').1.trans_eq (leafData z (mem_erase.mpr ⟨nz,hz⟩)).1
  rw [equ] at eq
  obtain ⟨size,matchGap⟩ := star_size hk h.gap penalty cap eq
  have d : D = 2*g := by rw [penalty,size]; norm_num; ring
  have two : (C.erase u).card = 2 := by rw [card_erase_of_mem hu,size]
  obtain ⟨v,w,vw,vs⟩ := card_eq_two.mp two
  have hv : v ∈ C.erase u := by simp [vs]
  have hw : w ∈ C.erase u := by simp [vs]
  obtain ⟨vu,hv'⟩ := mem_erase.mp hv
  obtain ⟨wu,hw'⟩ := mem_erase.mp hw
  have uv := edges v hv' vu
  refine ⟨matchGap,u,v,w,Ne.symm vu,Ne.symm wu,vw,?_,
    (leafData v hv).1.trans d,(leafData w hw).1.trans d,?_⟩
  · rw [← vs,insert_erase hu]
  exact unique_neighbor h hu uv (low v hv' uv) hw' wu

end Clipping

variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
  {A : V → V → ℝ} {g μ ρ : ℝ} {p : V → L}

/-- A nonsingleton block attains the mass bound exactly for a path on
three vertices with edge weights twice the resolution and gap equal to it. -/
theorem weighted_equality (h : GapGraph A g μ ρ) (hp : Dense p (cpm A g)) (i : L)
    (hk : 2 ≤ (block p i).card) :
    2*μ*(block p i).card = 3*cut (cpm A g) (block p i) (block p i) ↔
    μ = g ∧ ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ block p i = {u,v,w} ∧
      A u v = 2*g ∧ A u w = 2*g ∧ A v w = 0 := by
  constructor
  · intro eq
    let C := block p i
    let x := surplus p (cpm A g)
    have eqx : ∀ u ∈ C, (∑ v ∈ C, cpm A g u v) = x u := by
      intro u hu
      have hi : p u = i := (mem_filter.mp hu).2
      unfold C
      rw [← hi,own]
    rw [cut,sum_congr rfl eqx] at eq
    refine Clipping.classify h hk rfl ?_ ?_ ?_ (hp.crossing h.pos i) eq
    · intro S sub
      exact (hp i S sub).trans_eq (sum_congr rfl fun u hu => eqx u (sub hu))
    · intro u hu
      have hs := hp i {u} (singleton_subset_iff.mpr hu)
      rw [cut,cut,sum_singleton,sum_singleton,sum_singleton,eqx u hu] at hs
      simpa [cpm,h.diag] using hs
    · intro u hu
      rw [degree_eq A p g u i hu]
      ring
  · rintro ⟨rfl,u,v,w,uv,uw,vw,eq,e,f,z⟩
    rw [eq,cpm_cut]
    simp [cut,uv,uw,vw,h.diag,h.sym v u,h.sym w u,h.sym w v,e,f,z]
    ring

/-- Equality holds exactly when every nonsingleton block attains the
path configuration of the block inequality. -/
theorem weighted_mass_iff [Fintype L] (h : GapGraph A g μ ρ) (hp : Dense p (cpm A g)) :
    2*μ*supportSize p = 3*score p (cpm A g) ↔
    ∀ i, 2 ≤ (block p i).card →
      μ = g ∧ ∃ u v w : V, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧ block p i = {u,v,w} ∧
        A u v = 2*g ∧ A u w = 2*g ∧ A v w = 0 := by
  rw [supportSize,← sum_fiberwise univ p (active p),score_fibres,mul_sum,mul_sum]
  have ha : ∀ i, (∑ u ∈ block p i, active p u) =
      if 2 ≤ (block p i).card then ((block p i).card:ℝ) else 0 := by
    intro i
    have e : ∀ u ∈ block p i, active p u = if 2 ≤ (block p i).card then 1 else 0 := by
      intro u hu
      unfold active
      rw [(mem_filter.mp hu).2]
    rw [sum_congr rfl e,sum_const,nsmul_eq_mul]
    split <;> simp
  change (∑ i, 2*μ*(∑ u ∈ block p i, active p u)) =
      (∑ i, 3*cut (cpm A g) (block p i) (block p i)) ↔ _
  rw [sum_eq_sum_iff_of_le (fun i _ => weighted_piece h hp i)]
  constructor
  · intro eq i hk
    apply (weighted_equality h hp i hk).mp
    simpa only [ha i,ite_eq_left hk] using eq i (mem_univ _)
  intro paths i _
  rw [ha]
  by_cases hk : 2 ≤ (block p i).card
  · rw [ite_eq_left hk]
    exact (weighted_equality h hp i hk).mpr (paths i hk)
  rw [ite_eq_right hk,mul_zero]
  have zero : cut (cpm A g) (block p i) (block p i) = 0 := by
    refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
    have e := card_le_one.mp (show (block p i).card ≤ 1 by omega) u hu v hv
    simp [cpm,e,h.diag]
  rw [zero,mul_zero]

end Leiden
