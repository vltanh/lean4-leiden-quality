module

public import LeidenQuality.Deterministic

@[expose] public section

/-! The first phase on cliques joined by partial matchings, a stopping
criterion, and finite estimates for the subunit resolution construction. -/
noncomputable section
open Finset
namespace Leiden.Cells
variable {V I L : Type} [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq L]

/-- All nonhubs have mass d. An outside cell has at most one neighbour
of any vertex, and no intercell edge touches a hub. -/
structure Cliques (A : V → V → ℝ) (R : V → I) (h : I → V) : Prop where
  home : ∀ i, R (h i) = i
  complete : ∀ u v, R u = R v → u ≠ v → A u v = 1
  external : ∀ u v, R u ≠ R v → A u v ≠ 0 →
     A u v = 1 ∧ u ≠ h (R u) ∧ v ≠ h (R v)
  unique : ∀ u v w, R u ≠ R v → R v = R w → A u v ≠ 0 → A u w ≠ 0 → v = w

def mass (R : V → I) (h : I → V) (t d : ℝ) (v : V) :=
  if v = h (R v) then t else d

def signed (A : V → V → ℝ) (R : V → I) (h : I → V) (t d l : ℝ) (x y : V) :=
  A x y - l * mass R h t d x * mass R h t d y

variable {A : V → V → ℝ} {R : V → I} {h : I → V} {t d l : ℝ}

omit [Fintype V] [DecidableEq I] in
theorem favoured (g : Cliques A R h) (ht : 0 < t) (hd : t < d)
    (hl : 0 < l) (hi : l*d*d < 1) :
    Local.Favoured (signed A R h t d l) R h := by
  have dp := ht.trans hd
  have mb : ∀ v, 0 < mass R h t d v ∧ mass R h t d v ≤ d := by
    intro v
    unfold mass; split
    · exact ⟨ht,hd.le⟩
    exact ⟨dp,le_rfl⟩
  have gt : 1-l*d*d < 1-l*d*t := sub_lt_sub_left (mul_lt_mul_of_pos_left hd (mul_pos hl dp)) _
  have e : ∀ u, u ≠ h (R u) → signed A R h t d l u (h (R u)) = 1-l*d*t := by
    intro u hu
    rw [signed,g.complete u _ (g.home _).symm hu]
    simp [mass,hu,g.home]
  refine ⟨g.home,?_,?_,?_,?_⟩
  · intro u v hr hn
    rw [signed,g.complete _ _ hr hn]
    exact sub_pos.mpr (lt_of_le_of_lt
      (mul_le_mul (mul_le_mul_of_nonneg_left (mb u).2 hl.le) (mb v).2 (mb v).1.le
        (mul_pos hl dp).le) hi)
  · intro u v hr hn hu hv
    rw [e u hu,signed,g.complete _ _ hr hn]
    have hv' : v ≠ h (R v) := by rw [← hr]; exact hv
    simpa [mass,hu,hv'] using gt
  · intro i u v hu hv nu nv
    rw [signed,signed,g.complete _ _ ((g.home _).trans hu.symm) (Ne.symm nu),
      g.complete _ _ ((g.home _).trans hv.symm) (Ne.symm nv)]
    simp [mass,g.home,hu,hv,nu,nv]
  intro u i hi' S hs
  have nonpos : ∀ v, A u v = 0 → signed A R h t d l u v ≤ 0 := by
    intro v hv
    rw [signed,hv]
    exact sub_nonpos.mpr (mul_pos (mul_pos hl (mb u).1) (mb v).1).le
  constructor
  · intro hu
    refine sum_nonpos fun v hv => nonpos v ?_
    by_contra hn
    exact (g.external u v (hi'.trans_eq (hs v hv).symm) hn).2.1 hu
  intro hu
  rw [e u hu]
  by_cases ex : ∃ v ∈ S, A u v ≠ 0
  · obtain ⟨v,hv,hn⟩ := ex
    have ne := hi'.trans_eq (hs v hv).symm
    obtain ⟨one,_,nv⟩ := g.external u v ne hn
    have rest : ∑ w ∈ S.erase v, signed A R h t d l u w ≤ 0 := by
      refine sum_nonpos fun w hw => nonpos w ?_
      obtain ⟨nw,hw'⟩ := mem_erase.mp hw
      by_contra nz
      exact nw (g.unique u v w ne ((hs v hv).trans (hs w hw').symm) hn nz).symm
    rw [← sum_erase_add _ _ hv,signed,one]
    exact lt_of_le_of_lt (add_le_of_nonpos_left rest) (by simpa [mass,hu,nv] using gt)
  have zz : ∑ w ∈ S, signed A R h t d l u w ≤ 0 :=
    sum_nonpos fun v hv => nonpos v (by by_contra hn; exact ex ⟨v,hv,hn⟩)
  exact zz.trans_lt ((sub_pos.mpr hi).trans gt)

omit [DecidableEq I] in
theorem first_phase (g : Cliques A R h) (ht : 0 < t) (hd : t < d)
    (hl : 0 < l) (hi : l*d*d < 1) {p z : V → L} (init : Function.Injective p)
    {us : List V} (cover : ∀ u, u ∈ us) (run : Local.Run (signed A R h t d l) p us z) :
    ∀ x y, z x = z y ↔ R x = R y :=
  Local.forced (favoured g ht hd hl hi).leads run init cover

/- A separated refinement of a strictly dense partition equals it. -/
omit [DecidableEq V] in
theorem stopping [Fintype L] {W : V → V → ℝ} {p : V → L}
    (strict : ∀ i S, S ⊆ block R i → S.Nonempty → S ≠ block R i →
       cut W S S < cut W S (block R i))
    (sub : ∀ x y, p x = p y → R x = R y) (sep : Separated p W) :
    ∀ x y, p x = p y ↔ R x = R y := by
  intro x y
  refine ⟨sub x y,?_⟩
  intro hr
  let S := block p (p x)
  let B := block R (R x)
  have sb : S ⊆ B := fun v hv => Local.member.mpr (sub _ _ (Local.member.mp hv))
  have le : cut W S B ≤ cut W S S := by
    have hle : ∀ j, cut W S (B.filter fun v => p v = j) ≤
        if p x = j then cut W S S else 0 := by
      intro j
      split
      next he =>
        subst j
        have eq : B.filter (fun v => p v = p x) = S := by
          ext v
          exact ⟨fun hv => Local.member.mpr (mem_filter.mp hv).2,
            fun hv => mem_filter.mpr ⟨sb hv,Local.member.mp hv⟩⟩
        rw [eq]
      next he =>
        by_cases hn : (B.filter fun v => p v = j).Nonempty
        · obtain ⟨u,hu⟩ := hn
          obtain ⟨hu',hu''⟩ := mem_filter.mp hu
          have eq : B.filter (fun v => p v = j) = block p j := by
            ext v
            rw [mem_filter,Local.member (p:=p)]
            refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
            exact Local.member.mpr ((sub v u (hv.trans hu''.symm)).trans (Local.member.mp hu'))
          rw [eq]; exact sep _ _ he
        simp [not_nonempty_iff_eq_empty.mp hn,cut]
    have sm := sum_le_sum (s:=univ) (fun j _ => hle j)
    simp only [sum_ite_eq,mem_univ,ite_true] at sm
    apply le_trans (le_of_eq ?_) sm
    unfold cut
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun u _ => (sum_fiberwise B p (W u)).symm
  have eq : S = B := by
    by_contra ne
    exact (not_lt_of_ge le) (strict (R x) S sb ⟨x,mem_own p x⟩ ne)
  have hy : y ∈ S := eq.symm ▸ (show y ∈ B from Local.member.mpr hr.symm)
  exact (Local.member.mp hy).symm

/-- The ordered separated pair count within one clique is at least
T times its deficit from the largest piece. -/
theorem concentration {J : Type} [Fintype J] (n : J → ℝ) (T r : ℝ)
    (sum : ∑ j, n j = T) (nonneg : ∀ j, 0 ≤ n j) (cap : ∀ j, n j ≤ T-r) :
    T*r ≤ ∑ j, n j * (T-n j) := by
  calc
    _ = ∑ j, n j * r := by rw [← sum_mul,sum]
    _ ≤ _ := sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [cap j]) (nonneg j)

/-- A partially moved clique gives a better local target than a vertical
matching even if we charge the cost of the whole row. -/
theorem intermediate {x T K L a s : ℝ} (xlo : L ≤ x) (xhi : x ≤ T-L)
    (gap : K + 10*a ≤ L) (hk : 0 ≤ K) (ha : 0 < a) (cap : s ≤ a*T) :
    s < x*(T-x-K) - 2*s := by
  have h1 := mul_nonneg (sub_nonneg.mpr xlo) (sub_nonneg.mpr xhi)
  have h2 := mul_le_mul_of_nonneg_right xhi hk
  have h3 := mul_le_mul_of_nonneg_left gap (show 0 ≤ T-L by linarith)
  have h4 := mul_le_mul_of_nonneg_left (show T ≤ 2*(T-L) by linarith) ha.le
  nlinarith [mul_pos ha (show 0 < T by linarith)]

/-- For a mixture of nearly whole and nearly empty cells, k counts
the small cells with a main piece in the chosen block. The error budget
covers missed matching edges and any extra volume in the k = 1 case. -/
theorem mixed {a k s localOffer externalOffer err : ℝ}
    (ha : 0 < a) (hs : 0 < s) (he : err ≤ s/a)
    (ext : externalOffer ≤ (1-8/a)*s + err)
    (one : k = 1 → (1-2/a)*s - err ≤ localOffer)
    (many : 2 ≤ k → (k-(1+2/a))*s - err ≤ localOffer)
    (cases : k = 1 ∨ 2 ≤ k) : externalOffer < localOffer := by
  have pos := div_pos hs ha
  have e : (1-8/a)*s = s - 8*(s/a) := by ring
  have e' : (1-2/a)*s = s - 2*(s/a) := by ring
  rcases cases with h|h
  · linarith [one h]
  have g : (1-2/a)*s ≤ (k-(1+2/a))*s :=
    mul_le_mul_of_nonneg_right (by linarith) hs.le
  linarith [many h]

/-- The near-whole-row case, expressed for the vertices in a target.
Only degree-d vertices receive an edge from the moving set. -/
theorem nearly_full {J : Type} (Y : Finset J) (links weight : J → ℝ) {m : ℝ}
    (threshold : 1 < m*d) (pay : ∀ y ∈ Y, 0 ≤ m * weight y)
    (matchings : ∀ y ∈ Y, links y ≤ 0 ∨ (links y ≤ 1 ∧ weight y = d)) :
    ∑ y ∈ Y, (links y - m * weight y) ≤ 0 := by
  refine sum_nonpos fun y hy => sub_nonpos.mpr ?_
  rcases matchings y hy with hn|⟨le,eq⟩
  · exact hn.trans (pay y hy)
  rw [eq]; exact le.trans threshold.le

end Leiden.Cells
