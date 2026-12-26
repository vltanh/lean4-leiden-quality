module

public import LeidenQuality.Deterministic

@[expose] public section

/-! The sharp resolution interval for the row partition. All cut sums use
the signed adjacency matrix, including its diagonal. -/
noncomputable section
open Finset
namespace Leiden.HubGrid
variable {a b : ℕ} {l : ℝ}

/-- Net offer to an ordinary vertex from the rest of its row. -/
def last (a b : ℕ) (l : ℝ) := (a : ℝ) - l * D a b * (U a b - D a b)

/-- Total signed weight between distinct rows. -/
def merge (a b : ℕ) (l : ℝ) := (a : ℝ) - l * U a b ^ 2

lemma pair_rows (i j : Fin b) (hij : i ≠ j) :
    cut (W l) (block (row (a:=a)) i) (block row j) = merge a b l := by
  unfold cut
  rw [sum_row]
  simp [signed_row,hij,Fintype.sum_option,deg,merge,U,D]
  ring

lemma last_eq {x : Pt a b} (hx : x.2 ≠ none) :
    (∑ y ∈ (block row (row x)).erase x, W l x y) = last a b l := by
  rw [sum_erase_eq_sub (mem_own row x),signed_row]
  simp [W,A,deg,hx,last,row]
  ring

/-- Every possible hub offer is bounded below by one of the extreme
offers. This includes the range in which ordinary pairs repel. -/
lemma offer_bound {x : Pt a b} (hx : x.2 ≠ none)
    (T : Finset (Pt a b)) (ht : hub (row x) ∈ T) (hn : x ∉ T)
    (hr : ∀ y ∈ T, row y = row x) :
    (1 - l * D a b * a ≤ ∑ y ∈ T, W l x y) ∧ l * D a b * D a b < 1 ∨
    (last a b l ≤ ∑ y ∈ T, W l x y) ∧ 1 ≤ l * D a b * D a b := by
  have pair : ∀ y, row y = row x → y ≠ x → y ≠ hub (row x) →
      W l x y = 1 - l * D a b * D a b := by
    intro y hy ne nh
    have ny : y.2 ≠ none := fun e => nh (Prod.ext hy e)
    have nz : x.2 ≠ y.2 := fun e => ne (Prod.ext hy e.symm)
    change y.1 = x.1 at hy
    simp [W,A,hy,nz,deg,hx,ny]
  rcases lt_or_ge (l * D a b * D a b) 1 with h|h
  · refine Or.inl ⟨?_,h⟩
    rw [← sum_erase_add _ _ ht]
    have hh : W l x (hub (row x)) = 1 - l * D a b * a := by simp [W,A,hub,row,deg,hx]
    rw [hh]
    refine le_add_of_nonneg_left (sum_nonneg fun y hy => ?_)
    obtain ⟨ne,hm⟩ := mem_erase.mp hy
    rw [pair y (hr y hm) (by rintro rfl; contradiction) ne]
    exact sub_nonneg.mpr h.le
  · refine Or.inr ⟨?_,h⟩
    have sub : T ⊆ (block row (row x)).erase x := fun y hy =>
      mem_erase.mpr ⟨fun e => hn (e ▸ hy), Local.member.mpr (hr y hy)⟩
    rw [← last_eq (l:=l) hx, ← sub_nonpos, ← sum_sdiff_eq_sub sub]
    refine sum_nonpos fun y hy => ?_
    obtain ⟨hy',ny⟩ := mem_sdiff.mp hy
    obtain ⟨ne,hm⟩ := mem_erase.mp hy'
    rw [pair y (Local.member.mp hm) ne (by rintro rfl; contradiction)]
    exact sub_nonpos.mpr h

variable (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ)) (hl : 0 < l)
include ha hb hl

lemma prefer_last (h : 1 ≤ l * D a b * D a b) (he : 0 < last a b l) :
    Local.Leads (W l) (row (a:=a) (b:=b)) hub := by
  have hd : 0 < D a b := by unfold D; linarith
  have hp : 0 < 1 - l * D a b * a := by
    have e : last a b l = 1 - l * D a b * a + (a-1:ℝ)*(1-l*D a b*D a b) := by
      unfold last U D; ring
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ (a:ℝ)-1) (sub_nonpos.mpr h)]
  have hh : ∀ i (v : Pt a b), row v = i → v ≠ hub i →
      W l (hub i) v = 1-l*D a b*a := by
    intro i v hv nv
    have n : v.2 ≠ none := fun e => nv (Prod.ext hv e)
    change v.1 = i at hv
    simp [W,A,hub,deg,hv,n,Ne.symm n]
    ring
  have nonpos : ∀ x y : Pt a b, (row x ≠ row y ∧ x = hub (row x)) ∨
      (x.2 ≠ none ∧ (row x ≠ row y ∨ y.2 ≠ none)) → W l x y ≤ 0 := by
    intro x y hyp
    have dp : ∀ z : Pt a b, 0 < deg z := by intro z; unfold deg; split <;> linarith
    rcases (simple a b).1 x y with hz|hz
    · rw [W,hz]; exact sub_nonpos.mpr (mul_pos (mul_pos hl (dp x)) (dp y)).le
    rcases hyp with ⟨ne,hx⟩|⟨nx,hy⟩
    · have e : x.2 = none := congrArg Prod.snd hx
      change x.1 ≠ y.1 at ne
      simp [A,ne,e] at hz
    have ny : y.2 ≠ none := by
      rcases hy with ne|ny
      · change x.1 ≠ y.1 at ne
        intro e; simp [A,ne,e,nx] at hz
      exact ny
    rw [W,hz]
    simpa [deg,nx,ny] using sub_nonpos.mpr h
  refine ⟨fun _ => rfl,?_,?_,?_,?_⟩
  · intro x y hx hy ne
    rw [hx, hh _ _ hy.symm (hx ▸ Ne.symm ne)]
    exact hp
  · intro i x y hx hy nx ny
    rw [hh i x hx nx,hh i y hy ny]
  · intro x i hi S hs hx
    exact sum_nonpos fun y hy => nonpos x y (.inl ⟨hi.trans_eq (hs y hy).symm,hx⟩)
  intro u hu T ht hn hr
  have nu : u.2 ≠ none := fun e => hu (Prod.ext rfl e)
  have pos := he.trans_le ((offer_bound (l:=l) nu T ht hn hr).resolve_left
    (fun bad => h.not_gt bad.2)).1
  refine ⟨pos,?_,?_⟩
  · intro v hv _ nv
    exact (nonpos u v (.inr ⟨nu,.inr fun e => nv (Prod.ext hv.symm e)⟩)).trans_lt pos
  intro i hi S hs
  exact lt_of_le_of_lt (sum_nonpos fun y hy =>
    nonpos u y (.inr ⟨nu,.inl (hi.trans_eq (hs y hy).symm)⟩)) pos

theorem leads (he : 0 < last a b l) :
    Local.Leads (W l) (row (a:=a) (b:=b)) hub := by
  rcases lt_or_ge (l*D a b*D a b) 1 with h|h
  · exact (favoured ⟨ha,hb,hl,h⟩).leads
  exact prefer_last ha hb hl h he

lemma fragment {x : Pt a b} (hx : x.2 ≠ none)
    (T : Finset (Pt a b)) (ht : hub (row x) ∈ T) (hn : x ∉ T)
    (hr : ∀ y ∈ T, row y = row x) (he : 0 ≤ last a b l) :
    let z := ∑ y ∈ T, W l x y
    0 ≤ z ∧ (0 < last a b l → 0 < z) ∧ 1-l*D a b*U a b < z := by
  have hd : 0 < D a b := by unfold D; linarith
  have hu : (a:ℝ) < U a b := by unfold U; nlinarith
  rcases offer_bound (l:=l) hx T ht hn hr with ⟨lo,sm⟩|⟨lo,_⟩
  · have h : (a:ℝ) < D a b := by unfold D; linarith
    have pos := sub_pos.mpr ((mul_lt_mul_of_pos_left h (mul_pos hl hd)).trans sm)
    exact ⟨pos.le.trans lo,fun _ => pos.trans_le lo,
      (sub_lt_sub_left (mul_lt_mul_of_pos_left hu (mul_pos hl hd)) _).trans_le lo⟩
  refine ⟨he.trans lo,fun h => h.trans_le lo,lt_of_lt_of_le ?_ lo⟩
  unfold last
  linarith [mul_pos (mul_pos hl hd) hd]

omit ha hb hl in
lemma diff_cut {i : Fin b} {S : Finset (Pt a b)} (sub : S ⊆ block row i) :
    cut (W l) S (block row i) - cut (W l) S S = cut (W l) S (block row i \ S) := by
  rw [cut,cut,cut,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => (sum_sdiff_eq_sub sub).symm

omit ha hb hl in
lemma swap_cut (S T : Finset (Pt a b)) :
    cut (W l) S T = cut (W l) T S := by
  unfold cut
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => symmetric _ _ _

lemma split_bound (he : 0 ≤ last a b l) {i : Fin b} {S T : Finset (Pt a b)}
    (hs : S ⊆ block row i) (ht : T ⊆ block row i) (dis : Disjoint S T)
    (hubT : hub i ∈ T) :
    0 ≤ cut (W l) S T ∧ (0 < last a b l → S.Nonempty → 0 < cut (W l) S T) ∧
    (∀ j, i ≠ j → S.Nonempty → cut (W l) S (block row j) < cut (W l) S T) := by
  have bound := fun x (hx : x ∈ S) => Local.member.mp (hs hx)
  have nh : ∀ x ∈ S, x.2 ≠ none := by
    intro x hx hn
    exact disjoint_left.mp dis hx (show x ∈ T by rw [show x = hub i from Prod.ext (bound x hx) hn]; exact hubT)
  have ff := fun x (hx : x ∈ S) => fragment ha hb hl (nh x hx) T
    (by rw [bound x hx]; exact hubT) (disjoint_left.mp dis hx)
    (fun y hy => (Local.member.mp (ht hy)).trans (bound x hx).symm) he
  refine ⟨sum_nonneg (fun x hx => (ff x hx).1),
    fun e hn => sum_pos (fun x hx => (ff x hx).2.1 e) hn,?_⟩
  intro j hij hn
  refine sum_lt_sum_of_nonempty hn fun x hx => ?_
  have ne : x.1 ≠ j := (bound x hx).trans_ne hij
  rw [signed_row]
  simpa [ne,nh x hx,deg] using (ff x hx).2.2

/-- Weak inequalities permit neutral moves at the endpoints. The strict
inequalities exclude every transfer that changes the row partition. -/
theorem sufficient (he : 0 ≤ last a b l) (hm : merge a b l ≤ 0) :
    SubsetOptimal (row (a:=a) (b:=b)) (W l) ∧
    (0 < last a b l → merge a b l < 0 → Local.Strict (W l) (row (a:=a) (b:=b))) := by
  have cuts : ∀ i (S : Finset (Pt a b)), S ⊆ block row i → S.Nonempty →
      let z := cut (W l) S (block row i) - cut (W l) S S
      0 ≤ z ∧ (0 < last a b l → S ≠ block row i → 0 < z) ∧
      ∀ j, i ≠ j → cut (W l) S (block row j) ≤ z ∧
        (merge a b l < 0 → cut (W l) S (block row j) < z) := by
    intro i S sub hn
    dsimp only
    rw [diff_cut sub]
    let T := block row i \ S
    have ht : T ⊆ block row i := sdiff_subset
    have dis : Disjoint S T := disjoint_left.mpr fun _ h k => (mem_sdiff.mp k).2 h
    by_cases hh : hub i ∈ S
    · obtain ⟨h0,hp,_⟩ := split_bound ha hb hl he ht sub dis.symm hh
      rw [swap_cut S]
      refine ⟨h0,fun e ne => hp e ?_,?_⟩
      · by_contra hn'
        exact ne (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp
          (not_nonempty_iff_eq_empty.mp hn')))
      intro j hij
      have out : cut (W l) S (block row j) ≤ merge a b l ∨ cut (W l) S (block row j) < 0 := by
        rcases le_or_gt 0 (1-l*D a b*U a b) with h|h
        · left
          rw [← pair_rows i j hij]
          refine sum_le_sum_of_subset_of_nonneg sub fun x hx nx => ?_
          have ne : x.1 ≠ j := (Local.member.mp hx).trans_ne hij
          have nh : x.2 ≠ none := by
            intro e
            exact nx ((show x = hub i from Prod.ext (Local.member.mp hx) e).symm ▸ hh)
          rw [signed_row]
          simpa [ne,nh,deg] using h
        right
        refine sum_neg (fun x hx => ?_) hn
        have ne : x.1 ≠ j := (Local.member.mp (sub hx)).trans_ne hij
        rw [signed_row,ite_eq_right ne]
        split
        · have u : 0 < U a b := by unfold U; positivity
          have d : 0 < deg x := by unfold deg D; split <;> linarith
          exact sub_neg.mpr (mul_pos (mul_pos hl d) u)
        next nx => simpa [deg,nx] using h
      rcases out with h|h
      · exact ⟨h.trans (hm.trans h0), fun m => h.trans_lt (m.trans_le h0)⟩
      exact ⟨h.le.trans h0,fun _ => h.trans_le h0⟩
    obtain ⟨h0,hp,ho⟩ := split_bound ha hb hl he sub ht dis
      (mem_sdiff.mpr ⟨mem_own row (hub i),hh⟩)
    exact ⟨h0,fun e _ => hp e hn,fun j hij => ⟨(ho j hij hn).le,fun _ => ho j hij hn⟩⟩
  refine ⟨⟨?_,?_⟩,fun e m => ⟨?_,?_⟩⟩
  · intro i S sub
    by_cases hn : S.Nonempty
    · exact sub_nonneg.mp (cuts i S sub hn).1
    simp [not_nonempty_iff_eq_empty.mp hn,cut]
  · intro i j hij S sub
    by_cases hn : S.Nonempty
    · exact ((cuts i S sub hn).2.2 j hij).1
    simp [not_nonempty_iff_eq_empty.mp hn,cut]
  · exact fun i S sub hn ne => sub_pos.mp ((cuts i S sub hn).2.1 e ne)
  exact fun i j hij S sub hn => ((cuts i S sub hn).2.2 j hij).2 m

/-- A single split and a single merge detect both ends of the interval. -/
theorem stability_iff :
    (SubsetOptimal (row (a:=a) (b:=b)) (W l) ↔ merge a b l ≤ 0 ∧ 0 ≤ last a b l) ∧
    (Local.Strict (W l) (row (a:=a) (b:=b)) ↔ merge a b l < 0 ∧ 0 < last a b l) := by
  have aa : 2 ≤ a := by exact_mod_cast ha
  have bb : 2 ≤ b := by exact_mod_cast hb
  let i : Fin b := ⟨0,by omega⟩
  let j : Fin b := ⟨1,by omega⟩
  let x : Pt a b := (i,some ⟨0,by omega⟩)
  have hij : i ≠ j := by simp [i,j]
  have sub : {x} ⊆ block row i := singleton_subset_iff.mpr (mem_own row x)
  have ne : {x} ≠ block row i := by
    intro e
    have hh : (hub i : Pt a b) ∈ block row i := mem_own row (hub i)
    rw [← e] at hh
    simp [x,hub] at hh
  have eq : cut (W l) {x} (block row i) - cut (W l) {x} {x} = last a b l := by
    rw [cut,cut,sum_singleton,sum_singleton,sum_singleton,
      ← sum_erase_eq_sub (mem_own row x)]
    exact last_eq (by simp [x])
  constructor
  · refine ⟨fun p => ⟨?_,?_⟩,fun h => (sufficient ha hb hl h.2 h.1).1⟩
    · rw [← pair_rows i j hij]
      exact p.separated _ _ hij
    rw [← eq]; exact sub_nonneg.mpr (p.1 i _ sub)
  refine ⟨fun p => ⟨?_,?_⟩,fun h => (sufficient ha hb hl h.2.le h.1.le).2 h.2 h.1⟩
  · have g := p.2 i j hij _ (Subset.refl _) ⟨x,mem_own row x⟩
    rwa [pair_rows i j hij,sub_self] at g
  rw [← eq]; exact sub_pos.mpr (p.1 i _ sub (singleton_nonempty x) ne)

/-- The upper endpoint alone controls the visit order. -/
theorem covering (he : 0 < last a b l) (us : List (Pt a b)) :
    (∃ z, Local.Run (W l) id us z) ∧
    ((∀ u, u ∈ us) → ∀ z, Local.Run (W l) id us z →
      ∀ x y, z x = z y ↔ row x = row y) := by
  have f := leads ha hb hl he
  refine ⟨Local.run_exists f us ?_, fun cover z r => Local.forced f r Function.injective_id cover⟩
  intro x y h
  change x = y at h
  exact ⟨congrArg row h,fun n => (n h).elim⟩

end Leiden.HubGrid
