module

public import LeidenQuality.HubGrid

@[expose] public section

/-! Resolution windows, normalized modularity and quantified all-order failures. -/
noncomputable section
open Finset
namespace Leiden.HubGrid
variable {a b : ℕ} {ρ : ℝ}

lemma mass_pos (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ)) : 0 < M a b := by
  unfold M U
  positivity

theorem window (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ))
    (hr : 1 ≤ ρ) (hu : ρ * (a+b:ℝ) ≤ (a:ℝ)*b) : Window a b (ρ / M a b) := by
  have hm := mass_pos ha hb
  have hp : 0 < ρ := by linarith
  have hd : 0 < D a b := by unfold D; linarith
  refine ⟨⟨ha,hb,div_pos hp hm,?_⟩,?_⟩
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_iff₀ hm,one_mul]
    have hlt : D a b < (a+b:ℝ) := by unfold D; linarith
    calc
      _ < ρ * (a+b:ℝ) * (a+b:ℝ) :=
        mul_lt_mul_of_pos_left hlt (mul_pos hp hd) |>.trans
          (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt hp) (by linarith))
      _ ≤ (a:ℝ)*b*(a+b:ℝ) := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = _ := by unfold M U; ring
  · rw [div_mul_eq_mul_div,div_mul_eq_mul_div,lt_div_iff₀ hm,one_mul]
    have he : (b:ℝ) < D a b := by unfold D; linarith
    exact mul_lt_mul_of_pos_right (he.trans_le (le_mul_of_one_le_left hd.le hr))
      (by unfold U; positivity)

theorem standard (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ)) :
    Window a b (1 / M a b) := by
  apply window ha hb le_rfl
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem row_quality (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ)) (ρ : ℝ) :
    Q ρ (row (a:=a) (b:=b)) = (a+1:ℝ)/(a+b:ℝ) - ρ/b := by
  rw [Q,row_score]
  have pa : 0 < (a:ℝ) := by linarith
  have pb : 0 < (b:ℝ) := by linarith
  unfold M U
  field_simp

theorem col_quality (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ)) (hr : 0 ≤ ρ) :
    (b-1:ℝ)/(a+b:ℝ) - ρ/a ≤ Q ρ (col (a:=a) (b:=b)) := by
  rw [Q,col_score]
  have pa : 0 < (a:ℝ) := by linarith
  have pb : 0 < (b:ℝ) := by linarith
  unfold M U D
  field_simp
  nlinarith [show 0 ≤ ρ * ((a:ℝ)+2*b-1) from mul_nonneg hr (by linarith)]

theorem upper {L : Type} [DecidableEq L] (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ))
    (hr : 0 ≤ ρ) (p : Pt a b → L) : Q ρ p ≤ 1 := by
  have hm := mass_pos ha hb
  rw [Q,div_le_iff₀ hm,one_mul]
  conv_rhs => rw [← mass]
  have hd : ∀ x : Pt a b, 0 ≤ deg x := fun x => (dbounds (standard ha hb).toPositive x).1.le
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [keep]
  split
  · exact sub_le_self _ (mul_nonneg (mul_nonneg (div_nonneg hr hm.le) (hd x)) (hd y))
  rcases (simple a b).1 x y with he|he <;> rw [he]
  norm_num

/-- Every refinement labels its quotient vertices by the old community.
Even arbitrary subset moves on this quotient cannot improve. -/
theorem persistent {l : ℝ} (hw : Window a b l) {J : Type} [Fintype J] [DecidableEq J]
    (r : Pt a b → J) (c : J → Fin b) (he : row = c ∘ r) :
    SubsetOptimal c (quotientWeight (W l) r) :=
  (stable hw).2.aggregate r c he

/-- A list may contain any repeats, including extra queue insertions. -/
theorem all_orders (hw : Window a b (ρ / M a b))
    {L : Type} [DecidableEq L] {p z : Pt a b → L} (init : Function.Injective p)
    {us : List (Pt a b)} (cover : ∀ u, u ∈ us) (run : Local.Run (W (ρ / M a b)) p us z) :
    (∀ x y, z x = z y ↔ row x = row y) ∧
    Q ρ z = (a+1:ℝ)/(a+b:ℝ) - ρ/b := by
  have he := Local.forced (favoured hw.toPositive).leads run init cover
  exact ⟨he, by rw [Q, Local.score_same _ he, ← Q, row_quality hw.ha hw.hb]⟩

theorem exists_run {l : ℝ} (hw : Window a b l) (us : List (Pt a b)) :
    ∃ z, Local.Run (W l) id us z := by
  apply Local.run_exists (favoured hw.toPositive).leads
  intro x y h
  change x = y at h
  subst y
  exact ⟨rfl,fun hn => (hn rfl).elim⟩

lemma fixed_step {J L : Type} [Fintype J] [DecidableEq J] [DecidableEq L]
    {p z : J → L} {B : J → J → ℝ} (hp : SubsetOptimal p B)
    {u : J} (v : Local.Visit B p u z) : z = p := by
  rcases v with ⟨e,_⟩|⟨j,_,imp,_⟩
  · exact e
  have hj : p u ≠ j := by intro he; rw [he] at imp; exact lt_irrefl _ imp
  have le := hp.2 (p u) j hj {u} (singleton_subset_iff.mpr (mem_own p u))
  have add := sum_erase_add (block p (p u)) (B u) (mem_own p u)
  have ne : u ∉ block p j := fun h => hj (Local.member.mp h)
  simp only [cut,sum_singleton] at le
  rw [Local.offer,Local.offer,erase_eq_of_notMem ne] at imp
  linarith

theorem fixed_run {J L : Type} [Fintype J] [DecidableEq J] [DecidableEq L]
    {p z : J → L} {B : J → J → ℝ} (hp : SubsetOptimal p B)
    {us : List J} (r : Local.Run B p us z) : z = p := by
  induction r with
  | nil => rfl
  | cons step _ ih =>
    have e := fixed_step hp step
    subst e
    exact ih hp

theorem all_refinements {l : ℝ} (hw : Window a b l)
    {J : Type} [Fintype J] [DecidableEq J] (r : Pt a b → J)
    (c : J → Fin b) (he : row = c ∘ r) {us : List J} {z : J → Fin b}
    (run : Local.Run (quotientWeight (W l) r) c us z) : z = c :=
  fixed_run (persistent hw r c he) run

/-- The column labels group all hubs together. This is only a witness,
so any improvement over them strengthens both inequalities. -/
theorem diagonal (ha : 2 ≤ (a:ℝ)) (hr : 1 ≤ ρ) (hρ : 2*ρ ≤ a) :
    Window a (a^2) (ρ / M a (a^2)) ∧
    Q ρ (row (a:=a) (b:=a^2)) = (1:ℝ)/a - ρ/(a:ℝ)^2 ∧
    1 - (1+ρ)/(a:ℝ) ≤ Q ρ (col (a:=a) (b:=a^2)) := by
  have pa : 0 < (a:ℝ) := by linarith
  have hb : 2 ≤ ((a^2:ℕ):ℝ) := by push_cast; nlinarith
  refine ⟨window ha hb hr ?_,?_,?_⟩
  · push_cast
    have l1 : (a:ℝ) + (a:ℝ)^2 ≤ 2 * (a:ℝ)^2 := by nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left l1 (show 0 ≤ ρ by linarith),
      mul_le_mul_of_nonneg_right hρ (sq_nonneg (a:ℝ))]
  · rw [row_quality ha hb]
    push_cast
    field_simp
    ring
  · apply le_trans _ (col_quality ha hb (show 0 ≤ ρ by linarith))
    push_cast
    apply le_of_eq
    field_simp
    ring

/-- At every fixed resolution at least one there are arbitrarily large
    graphs with a uniform all-schedules gap approaching one and factor
    approaching zero. The competitor can be any maximizer. -/
theorem arbitrarily_bad (hr : 1 ≤ ρ) (N : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∃ a : ℕ, N < a ∧
    Window a (a^2) (ρ / M a (a^2)) ∧
    Local.Strict (W (ρ / M a (a^2))) (row (a:=a) (b:=a^2)) ∧
    1 - ε < Q ρ (col (a:=a) (b:=a^2)) ∧
    ∀ (us : List (Pt a (a^2))), (∃ z, Local.Run (W (ρ / M a (a^2))) id us z) ∧
      ((∀ u, u ∈ us) → ∀ z, Local.Run (W (ρ / M a (a^2))) id us z →
      ∀ (L : Type) [DecidableEq L] (q : Pt a (a^2) → L), Q ρ (col (a:=a) (b:=a^2)) ≤ Q ρ q →
        (∀ x y, z x = z y ↔ row x = row y) ∧ 0 < Q ρ z ∧
        Q ρ z < ε * Q ρ q ∧ 1 - ε < Q ρ q - Q ρ z) := by
  obtain ⟨a,ha⟩ := exists_nat_gt ((N:ℝ) + 2*(1+ρ) + (2+ρ)/ε)
  have he : 0 < (2+ρ)/ε := div_pos (by linarith) ep
  have hn : N < a := by exact_mod_cast (show (N:ℝ) < a by linarith)
  have h2 : 2 ≤ (a:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have h3 : 2*(1+ρ) < (a:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have pa : 0 < (a:ℝ) := by linarith
  have ps : (2+ρ)/(a:ℝ) < ε := (div_lt_iff₀ pa).mpr (by
    have hx : (2+ρ)/ε < (a:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    linarith [(div_lt_iff₀ ep).mp hx])
  obtain ⟨hw,eq,low⟩ := diagonal h2 hr (by linarith)
  have hh : (1+ρ)/(a:ℝ) < 1/2 := (div_lt_iff₀ pa).mpr (by linarith)
  have c : (2+ρ)/(a:ℝ) = (1+ρ)/(a:ℝ) + 1/(a:ℝ) := by ring
  have pos : 0 < 1/(a:ℝ) - ρ/(a:ℝ)^2 := by field_simp; linarith
  have hi : 1/(a:ℝ) - ρ/(a:ℝ)^2 ≤ 1/(a:ℝ) :=
    sub_le_self _ (div_nonneg (by linarith) (sq_nonneg _))
  have ratio : 1/(a:ℝ) < ε/2 := by
    have h : 1/(a:ℝ) ≤ (1+ρ)/(a:ℝ) :=
      div_le_div_of_nonneg_right (by linarith) pa.le
    linarith
  refine ⟨a,hn,hw,(stable hw).1,by linarith,?_⟩
  intro us
  refine ⟨exists_run hw us,?_⟩
  intro h z run L inst q hq
  have same := Local.forced (favoured hw.toPositive).leads run Function.injective_id h
  have heq : Q ρ z = Q ρ (row (a:=a) (b:=a^2)) := by
    unfold Q; rw [Local.score_same _ same]
  have hq' : 1/2 < Q ρ q := by linarith
  refine ⟨same,by linarith,?_,by linarith⟩
  linarith [mul_lt_mul_of_pos_left hq' ep]

end Leiden.HubGrid
