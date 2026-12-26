module

public import LeidenQuality.Cuts
public import LeidenQuality.Leaves

@[expose] public section

/-! Stable packings of stars in an incidence graph. Edges between
centres are unrestricted except for the bound on links between stars. -/
noncomputable section
open Finset
namespace Leiden.Incidence
open Leaves
variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]
variable {A : V → V → ℝ} {g : ℝ} {r : ℕ} {p : V → L}

def IsStar (A : V → V → ℝ) (core : V → Prop) (r : ℕ) (C : Finset V) (x : V) :=
  x ∈ C ∧ core x ∧ C.card = r+1 ∧
  ∀ v ∈ C, v ≠ x → ¬core v ∧ A x v = 1

omit [Fintype V] in
lemma cross {S T : Finset V} (h : ∀ u ∈ S, u ∉ T) :
    cut (cpm A g) S T = cut A S T - g*S.card*T.card := by
  have e : ∀ u ∈ S, ∑ v ∈ T, cpm A g u v = (∑ v ∈ T, A u v) - T.card*g := by
    intro u hu
    have hn : ∀ v ∈ T, u ≠ v := fun v hv huv => h u hu (huv.symm ▸ hv)
    simp only [cpm,sum_sub_distrib]
    rw [sum_congr (s₁ := T) (g := fun _ => g) rfl
      (fun v hv => ite_eq_right (hn v hv)),sum_const,nsmul_eq_mul]
  unfold cut
  rw [sum_congr rfl e,sum_sub_distrib,sum_const,nsmul_eq_mul]
  ring

omit [Fintype V] [DecidableEq V] in
lemma leaf_cut {core : V → Prop} (free : ∀ u v, ¬core u → ¬core v → A u v = 0)
    (cap : ∀ u v, A u v ≤ 1)
    {C S : Finset V} {x : V} (hs : IsStar A core r C x)
    (hleaf : ∀ v ∈ S, ¬core v) :
    cut A S C ≤ S.card := by
  have e : ∀ u ∈ S, ∑ v ∈ C, A u v = A u x := by
    intro u hu
    rw [sum_eq_single_of_mem x hs.1]
    exact fun v hv hn => free u v (hleaf u hu) (hs.2.2.2 v hv hn).1
  rw [cut,sum_congr rfl e]
  simpa using sum_le_sum (s := S) (fun u _ => cap u x)

omit [Fintype V] in
lemma split_cost {core : V → Prop} (free : ∀ u v, ¬core u → ¬core v → A u v = 0)
    (sym : ∀ u v, A u v = A v u) {C S : Finset V} {x : V}
    (hs : IsStar A core r C x) (sub : S ⊆ C) :
    cut (cpm A g) S C - cut (cpm A g) S S =
    if x ∈ S then ((r:ℝ)+1-S.card)*(1-g*S.card)
    else S.card*(1-g*((r:ℝ)+1-S.card)) := by
  have hc : ((C \ S).card:ℝ) = (r:ℝ)+1-S.card := by
    rw [card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),hs.2.2.1,Nat.cast_add,Nat.cast_one]
  have e : cut (cpm A g) S C - cut (cpm A g) S S = cut (cpm A g) S (C \ S) := by
    unfold cut
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun u _ => (sum_sdiff_eq_sub sub).symm
  rw [e,cross (fun u hu h => (mem_sdiff.mp h).2 hu),hc]
  by_cases hx : x ∈ S
  · have he : cut A S (C \ S) = ((C \ S).card:ℝ) := by
      unfold cut
      rw [sum_eq_single_of_mem x hx]
      · have eq : ∀ v ∈ C \ S, A x v = 1 := by
          intro v hv
          obtain ⟨hv',hn⟩ := mem_sdiff.mp hv
          exact (hs.2.2.2 v hv' (fun h => hn (h.symm ▸ hx))).2
        rw [sum_congr rfl eq,sum_const,nsmul_eq_mul,mul_one]
      · intro u hu hn
        refine sum_eq_zero fun v hv => ?_
        obtain ⟨hv',hvn⟩ := mem_sdiff.mp hv
        exact free u v (hs.2.2.2 u (sub hu) hn).1
          (hs.2.2.2 v hv' (fun h => hvn (h.symm ▸ hx))).1
    rw [ite_eq_left hx,he,hc]; ring
  · have he : ∀ u ∈ S, ∑ v ∈ C \ S, A u v = 1 := by
      intro u hu
      have h := hs.2.2.2 u (sub hu) (fun e => hx (e ▸ hu))
      rw [sum_eq_single_of_mem x (mem_sdiff.mpr ⟨hs.1,hx⟩),sym,h.2]
      exact fun v hv hn => free u v h.1 (hs.2.2.2 v (mem_sdiff.mp hv).1 hn).1
    rw [ite_eq_right hx,cut,sum_congr rfl he,sum_const,nsmul_eq_mul]; ring

/-- At most two links to another full star are harmless when r ≥ 2. -/
theorem two_links (h : Threshold g r) (hr : 2 ≤ r) {k e : ℝ}
    (hk : k = 1 ∨ 2 ≤ k) (he : e ≤ 2) (hc : 0 ≤ ((r:ℝ)+1-k)*(1-g*k)) :
    e-g*k*((r:ℝ)+1) ≤ ((r:ℝ)+1-k)*(1-g*k) := by
  rcases hk with rfl|hk
  · have h2 : 2 ≤ (r:ℝ) := by exact_mod_cast hr
    nlinarith [h.after,h.one,h.before]
  · linarith [mul_le_mul_of_nonneg_left h.after (by linarith : 0 ≤ k)]

/-- Every block is either a full star or a spare non-core singleton.
    This theorem checks all subset transfers on the labelled graph. -/
theorem stable (h : Threshold g r) (hr : 2 ≤ r) (core : V → Prop)
    (free : ∀ u v, ¬core u → ¬core v → A u v = 0)
    (cap : ∀ u v, A u v ≤ 1)
    (sym : ∀ u v, A u v = A v u)
    (pos : ∀ u v, 0 ≤ A u v)
    (shape : ∀ i, block p i = ∅ ∨ (∃ u, block p i = {u} ∧ ¬core u) ∨
      ∃ x, IsStar A core r (block p i) x)
    (link : ∀ i j, i ≠ j → cut A (block p i) (block p j) ≤ 2) :
    SubsetOptimal p (cpm A g) := by
  have dense : Dense p (cpm A g) := by
    intro i S hs
    rcases shape i with e|⟨u,e,_⟩|⟨x,hx⟩
    · rw [e] at hs ⊢; simp [subset_empty.mp hs]
    · rw [e] at hs ⊢
      rcases subset_singleton_iff.mp hs with rfl|rfl <;> simp [cut]
    rw [← sub_nonneg,split_cost free sym hx hs]
    have hk := card_le_card hs
    rw [hx.2.2.1] at hk
    split_ifs with hmem
    · apply split_centre h
      rcases Nat.eq_or_lt_of_le hk with hh|hh
      · right; simp [hh]
      · left; exact_mod_cast (Nat.lt_succ_iff.mp hh)
    · by_cases hz : S = ∅
      · simp [hz]
      have h1 : 1 ≤ (S.card:ℝ) := by exact_mod_cast card_pos.mpr (ne_empty_iff_nonempty.mp hz)
      exact mul_nonneg (Nat.cast_nonneg _) (by nlinarith [h.before,h.hg])
  refine ⟨dense,?_⟩
  intro i j hij S hs
  have hc := sub_nonneg.mpr (dense i S hs)
  by_cases hz : S = ∅
  · simp [hz,cut]
  have hk : 1 ≤ S.card := card_pos.mpr (ne_empty_iff_nonempty.mp hz)
  have hk' : 1 ≤ (S.card:ℝ) := by exact_mod_cast hk
  rw [cross (by
    intro u hu hv
    exact hij ((mem_filter.mp (hs hu)).2.symm.trans (mem_filter.mp hv).2))]
  have leaf : (∀ u ∈ S, ¬core u) →
      cut A S (block p j) - g*S.card*(block p j).card ≤ 0 := by
    intro hl
    rcases shape j with e|⟨v,e,hv⟩|⟨y,hy⟩
    · simp [e,cut]
    · have he : ∀ u ∈ S, A u v = 0 := fun u hu => free u v (hl u hu) hv
      rw [e,cut]
      simp only [sum_singleton,sum_eq_zero he,card_singleton,Nat.cast_one,mul_one]
      exact sub_nonpos.mpr (mul_nonneg h.hg.le (Nat.cast_nonneg _))
    have h1 := leaf_cut free cap hy hl
    rw [hy.2.2.1,Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left h.after (Nat.cast_nonneg (α := ℝ) S.card)]
  rcases shape i with e|⟨u,e,hu⟩|⟨x,hx⟩
  · rw [e] at hs; exact (hz (subset_empty.mp hs)).elim
  · apply le_trans (leaf _) hc
    intro v hv
    have h' := hs hv
    rw [e,mem_singleton] at h'; exact h'.symm ▸ hu
  by_cases hm : x ∈ S
  · rw [split_cost free sym hx hs,ite_eq_left hm] at hc ⊢
    have hcard := card_le_card hs
    rw [hx.2.2.1] at hcard
    rcases shape j with e|⟨v,e,hv⟩|⟨y,hy⟩
    · simpa [e,cut] using hc
    · have he : cut A S {v} ≤ 1 := by
        unfold cut
        simp only [sum_singleton]
        rw [sum_eq_single_of_mem x hm]
        · exact cap x v
        exact fun u hu hn => free u v (hx.2.2.2 u (hs hu) hn).1 hv
      rw [e,card_singleton,Nat.cast_one]
      apply sub_nonpos.mp
      apply move_centre h hk' _ le_rfl he
      rcases Nat.eq_or_lt_of_le hcard with hh|hh
      · right; simp [hh]
      · left; exact_mod_cast (Nat.lt_succ_iff.mp hh)
    · rw [hy.2.2.1,Nat.cast_succ]
      apply two_links h hr _ _ hc
      · by_cases hu : S.card = 1
        · left; simp [hu]
        · right; exact_mod_cast (show 2 ≤ S.card by omega)
      exact le_trans (sum_le_sum_of_subset_of_nonneg hs
        (fun u _ _ => sum_nonneg fun v _ => pos u v)) (link i j hij)
  apply le_trans (leaf _) hc
  exact fun u hu => (hx.2.2.2 u (hs hu) (fun e => hm (e ▸ hu))).1

end Leiden.Incidence

namespace Leiden.Incidence
open Leaves
variable {g : ℝ} {r : ℕ}

/-- Lower occupancy gives a strictly higher offer, positive up to r. -/
theorem least_offer (h : Threshold g r) (k l : ℕ) (hk : k < r) (hl : k < l) :
    0 < 1-g*((k:ℝ)+1) ∧ 1-g*((l:ℝ)+1) < 1-g*((k:ℝ)+1) := by
  have h1 : (k:ℝ)+1 ≤ r := by exact_mod_cast hk
  have h2 : (k:ℝ) < l := by exact_mod_cast hl
  constructor <;> nlinarith [h.hg,h.before]

/-- A window contains an arrival naming every centre first. If every
    load starts at least j, a centre still at j is a best positive
    target at its named arrival and its load must increase. -/
theorem window_step (h : Threshold g r) {j x y z : ℕ} (hj : j < r)
    (hx : j ≤ x) (hy : x ≤ y) (hz : y ≤ z)
    (choose : y = j → 0 < 1-g*((y:ℝ)+1) → y < z) :
    j+1 ≤ z := by
  by_cases he : y = j
  · have e := choose he (least_offer h y (y+1) (by omega) (by omega)).1
    omega
  omega

theorem windows {I : Type} (h : Threshold g r) (load atVisit : ℕ → I → ℕ)
    (bounds : ∀ j i, load j i ≤ r)
    (time : ∀ j, j < r → ∀ i, load j i ≤ atVisit j i ∧ atVisit j i ≤ load (j+1) i)
    (choice : ∀ j, j < r → ∀ i, atVisit j i = j →
      0 < 1-g*((atVisit j i:ℝ)+1) → atVisit j i < load (j+1) i) :
    ∀ i, load r i = r := by
  have hh : ∀ j, j ≤ r → ∀ i, j ≤ load j i := by
    intro j
    induction j with
    | zero => exact fun _ _ => Nat.zero_le _
    | succ j ih =>
      intro hj i
      exact window_step h hj (ih (by omega) i) (time j hj i).1 (time j hj i).2 (choice j hj i)
  exact fun i => le_antisymm (bounds r i) (hh r le_rfl i)

/-- If a centre has any attached leaf, it never wants to move.
    If it has none, an available private singleton is a best target. -/
theorem private_first (h : Threshold g r) {e v : ℝ} (he : e ≤ 1) (hv : 1 ≤ v)
    (k : ℕ) : e-g*v ≤ 1-g ∧ (1 ≤ k → e-g*v ≤ (k:ℝ)*(1-g)) := by
  have h1 : e-g*v ≤ 1-g := by nlinarith [h.hg]
  refine ⟨h1,fun hk => ?_⟩
  have h2 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  nlinarith [h.one]
end Leiden.Incidence
