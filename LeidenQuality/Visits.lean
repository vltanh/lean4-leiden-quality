module

public import LeidenQuality.Aggregate

@[expose] public section

/-! Local moving with arbitrary strict best responses. States are labelings,
    so the same physical community may have different names in different runs. -/
noncomputable section
open Finset
namespace Leiden.Local
variable {V I L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]

def offer (W : V → V → ℝ) (p : V → L) (u : V) (j : L) :=
  ∑ v ∈ (block p j).erase u, W u v

lemma as_sum (W : V → V → ℝ) (p : V → L) (u : V) (j : L) :
    offer W p u j = ∑ v, if v ≠ u ∧ p v = j then W u v else 0 := by
  rw [offer, ← sum_filter]
  congr 1
  ext v
  simp [block]

/-- Even the modularity matrix diagonal is allowed. It cancels from a move. -/
theorem delta (W : V → V → ℝ) (sym : ∀ u v, W u v = W v u)
    (p : V → L) (u : V) (j : L) :
    score (Function.update p u j) W - score p W =
      2 * (offer W p u j - offer W p u (p u)) := by
  let f := fun v => (if v ≠ u ∧ p v = j then W u v else 0) -
                    (if v ≠ u ∧ p v = p u then W u v else 0)
  have e : ∀ x y, keep (Function.update p u j) W x y - keep p W x y =
      (if u=x then f y else 0) + (if u=y then f x else 0) := by
    intro x y
    by_cases hx : x = u
    · subst x
      by_cases hy : y = u
      · subst y; simp [keep, f]
      simp [keep, f, hy, Ne.symm hy, eq_comm (a := p y)]
    by_cases hy : y = u
    · subst y
      simp [keep, f, hx, Ne.symm hx, sym x u]
    simp [keep, hx, hy, Ne.symm hx, Ne.symm hy]
  rw [score,score,total,total,← sum_sub_distrib,as_sum,as_sum,← sum_sub_distrib]
  change _ = 2 * ∑ v, f v
  simp only [← sum_sub_distrib,e,sum_add_distrib]
  conv_lhs =>
    lhs
    rw [sum_comm]
  simp only [sum_ite_eq,mem_univ,ite_true,two_mul]

/-- Staying, including ties with the current block, or strictly improving
    to any maximizer. A vacant label represents a fresh singleton. -/
def Visit (W : V → V → ℝ) (p : V → L) (u : V) (q : V → L) : Prop :=
  (q = p ∧ 0 ≤ offer W p u (p u) ∧ ∀ j, offer W p u j ≤ offer W p u (p u)) ∨
  ∃ j, q = Function.update p u j ∧ offer W p u (p u) < offer W p u j ∧
    0 ≤ offer W p u j ∧ ∀ i, offer W p u i ≤ offer W p u j

inductive Run (W : V → V → ℝ) : (V → L) → List V → (V → L) → Prop
  | nil (p) : Run W p [] p
  | cons {p u q us z} (step : Visit W p u q) (tail : Run W q us z) :
      Run W p (u :: us) z

variable {W : V → V → ℝ} {R : V → I} {h : I → V} {p q z : V → L}

/-- One distinguished vertex per block. All internal pairs are positive.
    The distinguished interaction strictly dominates any outside fragment. -/
structure Favoured (W : V → V → ℝ) (R : V → I) (h : I → V) : Prop where
  home : ∀ i, R (h i) = i
  inside : ∀ u v, R u = R v → u ≠ v → 0 < W u v
  first : ∀ u v, R u = R v → u ≠ v → u ≠ h (R u) → v ≠ h (R u) →
    W u v < W u (h (R u))
  equal : ∀ i u v, R u = i → R v = i → u ≠ h i → v ≠ h i → W (h i) u = W (h i) v
  outside : ∀ u i, R u ≠ i → ∀ S : Finset V, (∀ v ∈ S, R v = i) →
    (u = h (R u) → (∑ v ∈ S, W u v) ≤ 0) ∧
    (u ≠ h (R u) → (∑ v ∈ S, W u v) < W u (h (R u)))

/-- Every block lies in one row and every nontrivial block contains its hub. -/
def Good (R : V → I) (h : I → V) (p : V → L) :=
  ∀ x y, p x = p y → R x = R y ∧ (x ≠ y → p x = p (h (R x)))

omit [Fintype V] [DecidableEq V] [DecidableEq L] in
lemma single (hp : Good R h p) {u : V} (hu : p u ≠ p (h (R u))) :
    ∀ v, p v = p u → v = u := by
  intro v he
  exact by_contra fun hn => hu ((hp u v he.symm).2 (Ne.symm hn))

omit [DecidableEq V] in
lemma member {v : V} {j : L} : v ∈ block p j ↔ p v = j := by simp [block]

/-- A nonhub prefers every fragment containing its own hub to an empty
target, a different singleton in its row, or a fragment of another row.
The interactions between ordinary vertices may have either sign. -/
structure Leads (W : V → V → ℝ) (R : V → I) (h : I → V) : Prop where
  home : ∀ i, R (h i) = i
  inside : ∀ u v, u = h (R u) → R u = R v → u ≠ v → 0 < W u v
  equal : ∀ i u v, R u = i → R v = i → u ≠ h i → v ≠ h i → W (h i) u = W (h i) v
  outside : ∀ u i, R u ≠ i → ∀ S : Finset V, (∀ v ∈ S, R v = i) →
    u = h (R u) → (∑ v ∈ S, W u v) ≤ 0
  prefer : ∀ u, u ≠ h (R u) → ∀ T : Finset V, h (R u) ∈ T → u ∉ T →
    (∀ v ∈ T, R v = R u) →
    0 < ∑ v ∈ T, W u v ∧
    (∀ v, R u = R v → u ≠ v → v ≠ h (R u) → W u v < ∑ x ∈ T, W u x) ∧
    (∀ i, R u ≠ i → ∀ S : Finset V, (∀ v ∈ S, R v = i) →
      (∑ v ∈ S, W u v) < ∑ x ∈ T, W u x)

omit [Fintype V] [DecidableEq V] in
lemma Favoured.leads (f : Favoured W R h) : Leads W R h := by
  refine ⟨f.home, fun u v _ => f.inside u v, f.equal,
    fun u i hi S hs => (f.outside u i hi S hs).1, ?_⟩
  intro u hu T ht hn hr
  have lo : W u (h (R u)) ≤ ∑ v ∈ T, W u v :=
    single_le_sum (fun v hv => (f.inside u v (hr v hv).symm
      (fun e => hn (e ▸ hv))).le) ht
  exact ⟨(f.inside _ _ (f.home _).symm hu).trans_le lo,
    fun v he ne nv => (f.first u v he ne hu nv).trans_le lo,
    fun i hi S hs => ((f.outside u i hi S hs).2 hu).trans_le lo⟩

lemma own_nonneg (f : Leads W R h) (hp : Good R h p) (u : V) :
    0 ≤ offer W p u (p u) := by
  by_cases hu : u = h (R u)
  · refine sum_nonneg fun v hv => ?_
    obtain ⟨hn,he⟩ := mem_erase.mp hv
    exact (f.inside u v hu (hp u v (member.mp he).symm).1 (Ne.symm hn)).le
  by_cases he : p u = p (h (R u))
  · exact (f.prefer u hu _ (mem_erase.mpr ⟨Ne.symm hu, member.mpr he.symm⟩)
      (notMem_erase _ _) (fun v hv => (hp v u (member.mp (mem_erase.mp hv).2)).1)).1.le
  exact sum_nonneg fun v hv => ((mem_erase.mp hv).1
    (single hp he v (member.mp (mem_erase.mp hv).2))).elim

lemma own_bound (f : Leads W R h) (hp : Good R h p) (u v : V) (hu : u = h (R u))
    (hn : v ≠ u) (he : p v = p u) : W u v ≤ offer W p u (p u) := by
  apply single_le_sum _ (mem_erase.mpr ⟨hn,member.mpr he⟩)
  intro x hx
  obtain ⟨h1,h2⟩ := mem_erase.mp hx
  exact (f.inside u x hu (hp u x (member.mp h2).symm).1 (Ne.symm h1)).le

lemma singleton_offer {u v : V} (hp : Good R h p) (hv : p v ≠ p (h (R v)))
    (hne : v ≠ u) (W : V → V → ℝ) : offer W p u (p v) = W u v := by
  have he : block p (p v) = {v} := by
    ext x; rw [member,mem_singleton]
    exact ⟨single hp hv x, fun e => congrArg p e⟩
  simp [offer,he,Ne.symm hne]

/-- A nonhub has a unique best label, whether or not it has already joined. -/
theorem best (f : Leads W R h) (hp : Good R h p) (u : V) (hu : u ≠ h (R u))
    (j : L) (hj : j ≠ p (h (R u))) :
    offer W p u j < offer W p u (p (h (R u))) := by
  obtain ⟨pos, same, other⟩ := f.prefer u hu ((block p (p (h (R u)))).erase u)
    (mem_erase.mpr ⟨Ne.symm hu, mem_own p _⟩) (notMem_erase _ _)
    (fun x hx => (hp x _ (member.mp (mem_erase.mp hx).2)).1.trans (f.home _))
  by_cases hz : ((block p j).erase u).Nonempty
  · obtain ⟨v,hv⟩ := hz
    obtain ⟨hn,hm⟩ := mem_erase.mp hv
    have he := member.mp hm
    by_cases hr : R u = R v
    · subst j
      have hv' : p v ≠ p (h (R v)) := by rw [← hr]; exact hj
      rw [singleton_offer hp hv' hn]
      exact same _ hr (Ne.symm hn) (fun h' => hj (congrArg p h'))
    exact other (R v) hr _ (fun x hx =>
      (hp x v ((member.mp (mem_erase.mp hx).2).trans he.symm)).1)
  · simpa [offer,not_nonempty_iff_eq_empty.mp hz] using pos

/-- If the hub moves, both it and its chosen neighbour were singletons. -/
lemma hub_move (f : Leads W R h) (hp : Good R h p) (u : V) (hu : u = h (R u))
    (j : L) (imp : offer W p u (p u) < offer W p u j) :
    (∀ v, p v = p u → v = u) ∧ ∃ v, p v = j ∧ R v = R u := by
  have hj : j ≠ p u := by rintro rfl; exact lt_irrefl _ imp
  have hpos := lt_of_le_of_lt (own_nonneg f hp u) imp
  have hne : ((block p j).erase u).Nonempty := by
    by_contra hz
    simp [offer,not_nonempty_iff_eq_empty.mp hz] at hpos
  obtain ⟨v,hv⟩ := hne
  have he := member.mp (mem_erase.mp hv).2
  have hr : R u = R v := by
    by_contra ht
    exact (not_lt_of_ge (f.outside u (R v) ht _ (fun x hx =>
      (hp x v ((member.mp (mem_erase.mp hx).2).trans he.symm)).1) hu)) hpos
  subst j
  have hv' : p v ≠ p (h (R v)) := by rw [← hr,← hu]; exact hj
  have hn := (mem_erase.mp hv).1
  rw [singleton_offer hp hv' hn] at imp
  refine ⟨?_,v,rfl,hr.symm⟩
  intro x hx
  by_contra h
  have e := f.equal (R u) x v (hp x u hx).1 hr.symm (hu ▸ h)
    (by rw [← hu]; exact hn)
  rw [← hu] at e
  exact (not_lt_of_ge ((own_bound f hp u x hu h hx).trans' e.symm.le)) imp

omit [Fintype V] [DecidableEq L] in
lemma extend (hp : Good R h p) (u : V) (j : L)
    (hs : ∀ v, p v = p u → v = u)
    (hr : ∀ v, p v = j → R v = R u)
    (hj : u = h (R u) ∨ p (h (R u)) = j) :
    let q := Function.update p u j
    Good R h q ∧ (∀ x y, p x = p y → q x = q y) := by
  let q := Function.update p u j
  have e : q u = j := Function.update_self _ _ _
  have hub : q (h (R u)) = j := by
    by_cases he : h (R u) = u
    · rw [he]; exact e
    rw [show q (h (R u)) = p (h (R u)) from Function.update_of_ne he _ _]
    exact hj.resolve_left (Ne.symm he)
  constructor
  · intro x y hxy
    change q x = q y at hxy
    change R x = R y ∧ (x ≠ y → q x = q (h (R x)))
    by_cases hx : x = u
    · subst x
      by_cases hy : y = u
      · subst y; exact ⟨rfl,fun h' => (h' rfl).elim⟩
      rw [e,show q y = p y from Function.update_of_ne hy _ _] at hxy
      exact ⟨(hr y hxy.symm).symm, fun _ => e.trans hub.symm⟩
    by_cases hy : y = u
    · subst y
      rw [e,show q x = p x from Function.update_of_ne hx _ _] at hxy
      refine ⟨hr x hxy,fun _ => ?_⟩
      rw [hr x hxy]
      exact (Function.update_of_ne hx j p).trans (hxy.trans hub.symm)
    rw [show q x = p x from Function.update_of_ne hx _ _,
        show q y = p y from Function.update_of_ne hy _ _] at hxy
    refine ⟨(hp x y hxy).1,fun hn => ?_⟩
    have he := (hp x y hxy).2 hn
    have hh : h (R x) ≠ u := by
      intro a; rw [a] at he; exact hx (hs x he)
    simp [q,hx,hh,he]
  · intro x y hxy
    by_cases hx : x = u
    · subst x; rw [hs y hxy.symm]
    by_cases hy : y = u
    · subst y; exact (hx (hs x hxy)).elim
    simp [hx,hy,hxy]

theorem step (f : Leads W R h) (hp : Good R h p) {u : V} (v : Visit W p u q) :
    Good R h q ∧ (∀ x y, p x = p y → q x = q y) ∧ q u = q (h (R u)) := by
  rcases v with ⟨rfl,_,hb⟩|⟨j,rfl,hj,_,hb⟩
  · refine ⟨hp,fun _ _ e => e,?_⟩
    by_contra he
    have hn : u ≠ h (R u) := fun e => he (congrArg q e)
    exact (not_lt_of_ge (hb _)) (best f hp u hn _ he)
  · by_cases hu : u = h (R u)
    · obtain ⟨hs,x,hx,hr⟩ := hub_move f hp u hu j hj
      have a := extend hp u j hs
        (fun y hy => (hp y x (hy.trans hx.symm)).1.trans hr) (.inl hu)
      exact ⟨a.1,a.2,congrArg _ hu⟩
    have he : j = p (h (R u)) := by
      by_contra he; exact (not_lt_of_ge (hb _)) (best f hp u hu _ he)
    subst j
    have hn : p u ≠ p (h (R u)) := by
      intro ht; rw [ht] at hj; exact lt_irrefl _ hj
    have a := extend hp u _ (single hp hn)
      (fun y hy => (hp y _ hy).1.trans (f.home _)) (.inr rfl)
    exact ⟨a.1,a.2,by simp [Ne.symm hu]⟩

theorem trace (f : Leads W R h) {us : List V} (run : Run W p us z)
    (hp : Good R h p) :
    Good R h z ∧ (∀ x y, p x = p y → z x = z y) ∧
      ∀ u ∈ us, z u = z (h (R u)) := by
  induction run with
  | nil => exact ⟨hp,fun _ _ e => e,by simp⟩
  | @cons p u q us z vis tail ih =>
    obtain ⟨hg,hm,he⟩ := step f hp vis
    obtain ⟨hz,hm',ha⟩ := ih hg
    refine ⟨hz,fun x y hxy => hm' x y (hm x y hxy),?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|ht
    · exact hm' _ _ he
    exact ha x ht

theorem forced (f : Leads W R h) {us : List V} (run : Run W p us z)
    (init : Function.Injective p) (cover : ∀ u, u ∈ us) :
    ∀ x y, z x = z y ↔ R x = R y := by
  have hp : Good R h p := by
    intro x y hx
    have e := init hx
    exact ⟨congrArg R e,fun h' => (h' e).elim⟩
  obtain ⟨hz,_,ha⟩ := trace f run hp
  refine fun x y => ⟨fun e => (hz x y e).1,fun e => ?_⟩
  rw [ha x (cover x),ha y (cover y),e]

theorem run_exists [Fintype L] (f : Leads W R h) (us : List V)
    (hp : Good R h p) : ∃ z, Run W p us z := by
  induction us generalizing p with
  | nil => exact ⟨_,.nil p⟩
  | cons u us ih =>
    obtain ⟨j,_,hj⟩ := exists_max_image univ (offer W p u) ⟨p u,mem_univ _⟩
    have hm : ∀ i, offer W p u i ≤ offer W p u j := fun i => hj i (mem_univ i)
    have hn := own_nonneg f hp u
    have existe : ∃ q, Visit W p u q := by
      rcases lt_or_ge (offer W p u (p u)) (offer W p u j) with hlt|hle
      · exact ⟨_,.inr ⟨j,rfl,hlt,(hn.trans hlt.le),hm⟩⟩
      exact ⟨p,.inl ⟨rfl,hn,fun i => (hm i).trans hle⟩⟩
    obtain ⟨q,hq⟩ := existe
    obtain ⟨z,hz⟩ := ih (step f hp hq).1
    exact ⟨z,.cons hq hz⟩

omit [DecidableEq V] in
lemma score_same [DecidableEq I] (W : V → V → ℝ)
    (he : ∀ x y, p x = p y ↔ R x = R y) : score p W = score R W := by
  simp only [score,total,keep,he]

/-- The split inequality is strict except for whole or empty blocks,
and every nonempty transfer to a different occupied block loses. -/
def Strict [DecidableEq I] (W : V → V → ℝ) (R : V → I) :=
  (∀ i S, S ⊆ block R i → S.Nonempty → S ≠ block R i →
     cut W S S < cut W S (block R i)) ∧
  (∀ i j, i ≠ j → ∀ S, S ⊆ block R i → S.Nonempty →
     cut W S (block R j) < cut W S (block R i) - cut W S S)

theorem stable [DecidableEq I] (f : Favoured W R h)
    (external : ∀ u j, R u ≠ j → ∑ v ∈ block R j, W u v < 0) :
    Strict W R ∧ SubsetOptimal R W := by
  have split : ∀ i S, S ⊆ block R i → S.Nonempty → S ≠ block R i →
      cut W S S < cut W S (block R i) := by
    intro i S sub hn hne
    have ex : (block R i \ S).Nonempty := by
      by_contra he
      exact hne (Subset.antisymm sub (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)))
    rw [← sub_pos,cut,cut,← sum_sub_distrib]
    refine sum_pos (fun x hx => ?_) hn
    rw [← sum_sdiff_eq_sub sub]
    refine sum_pos (fun y hy => ?_) ex
    obtain ⟨hy',ny⟩ := mem_sdiff.mp hy
    exact f.inside x y ((member.mp (sub hx)).trans (member.mp hy').symm)
      (fun e => ny (e ▸ hx))
  have hd : Dense R W := by
    intro i S sub
    by_cases hz : S.Nonempty
    · by_cases he : S = block R i
      · rw [he]
      exact (split i S sub hz he).le
    simp [not_nonempty_iff_eq_empty.mp hz,cut]
  have targ : ∀ i j, i ≠ j → ∀ S, S ⊆ block R i → S.Nonempty →
      cut W S (block R j) < cut W S (block R i) - cut W S S := by
    intro i j hij S sub hn
    apply lt_of_lt_of_le _ (sub_nonneg.mpr (hd i S sub))
    exact sum_neg (fun x hx => external x j ((member.mp (sub hx)).trans_ne hij)) hn
  refine ⟨⟨split,targ⟩,hd,?_⟩
  intro i j hij S sub
  by_cases hn : S.Nonempty
  · exact (targ i j hij S sub hn).le
  simp [not_nonempty_iff_eq_empty.mp hn,cut]

end Leiden.Local
