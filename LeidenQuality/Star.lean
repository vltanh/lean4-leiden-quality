module

public import LeidenQuality.Sparsity
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

@[expose] public section
/-! A grid of stars, with a clique in each column. All statements
    below use the same pair score as the general lower bound. -/
noncomputable section
open Finset
namespace Leiden.Star
variable {a b : ℕ}
abbrev Pt (b a : ℕ) := Fin b × Fin a
abbrev row : Pt b a → Fin b := Prod.fst
abbrev col : Pt b a → Fin a := Prod.snd

def hub (o : Fin a) (u : Pt b a) : ℝ := if u.2 = o then 1 else 0

def adj (o : Fin a) (u v : Pt b a) : ℝ :=
  if u.1 = v.1 then hub o u + hub o v - 2*hub o u*hub o v
  else if u.2 = v.2 then 1 else 0

theorem simple (o : Fin a) :
    (∀ u v : Pt b a, adj o u v = 0 ∨ adj o u v = 1) ∧
    (∀ u v : Pt b a, adj o u v = adj o v u) ∧
    (∀ u : Pt b a, adj o u u = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro u v; unfold adj hub; split_ifs <;> norm_num
  · intro u v
    unfold adj
    by_cases h : u.1 = v.1
    · rw [ite_eq_left h,ite_eq_left h.symm]; ring
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
      by_cases k : u.2 = v.2 <;> simp [k,Ne.symm]
  · intro u; unfold adj; rw [ite_eq_left rfl]; unfold hub; split <;> norm_num

lemma sum_row (i : Fin b) (f : Pt b a → ℝ) :
    (∑ u ∈ block row i, f u) = ∑ j, f (i,j) := by
  rw [block, sum_filter, Fintype.sum_prod_type]
  simp only [row]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]

lemma sum_col (j : Fin a) (f : Pt b a → ℝ) :
    (∑ u ∈ block col j, f u) = ∑ i, f (i,j) := by
  rw [block, sum_filter, Fintype.sum_prod_type]
  simp only [col,sum_ite_eq',mem_univ,ite_true]

lemma card_row (a : ℕ) (i : Fin b) :
    ((block (row (a:=a)) i).card:ℝ) = a := by
  simpa using sum_row i (fun _ : Pt b a => 1)

lemma hub_mass (o : Fin a) (i : Fin b) (S : Finset (Pt b a)) (hs : S ⊆ block row i) :
    ∑ u ∈ S, hub o u = if (i,o) ∈ S then 1 else 0 := by
  have e : ∀ u ∈ S, hub o u = if u = (i,o) then 1 else 0 := by
    intro u hu
    have h : u.1 = i := (mem_filter.mp (hs hu)).2
    simp [hub,Prod.ext_iff,h]
  rw [sum_congr rfl e,sum_ite_eq']

lemma sums (o : Fin a) (g : ℝ) (i : Fin b) (S T : Finset (Pt b a))
    (hs : S ⊆ block row i) (ht : T ⊆ block row i) (hst : S ⊆ T) :
    cut (cpm (adj o) g) S T =
      let s : ℝ := if (i,o) ∈ S then 1 else 0
      let t : ℝ := if (i,o) ∈ T then 1 else 0
      s*T.card+t*S.card-2*s*t-g*S.card*((T.card:ℝ)-1) := by
  have e : ∀ u ∈ S, ∑ v ∈ T, cpm (adj o) g u v =
      ∑ v ∈ T, (hub o u+hub o v-2*hub o u*hub o v - g + (if u=v then g else 0)) := by
    intro u hu
    refine sum_congr rfl fun v hv => ?_
    have e1 : u.1 = i := (mem_filter.mp (hs hu)).2
    have e2 : v.1 = i := (mem_filter.mp (ht hv)).2
    unfold cpm adj
    rw [ite_eq_left (e1.trans e2.symm)]
    split_ifs <;> ring
  have hh : ∀ u ∈ S, ∑ v ∈ T, cpm (adj o) g u v =
      T.card * hub o u + (∑ v ∈ T, hub o v) - 2*hub o u*(∑ v ∈ T, hub o v) -
       T.card*g + g := by
    intro u hu
    rw [e u hu]
    simp only [sum_add_distrib,sum_sub_distrib,sum_ite_eq,ite_eq_left (hst hu),← mul_sum,
      sum_const,nsmul_eq_mul]
  unfold cut
  rw [sum_congr rfl hh]
  simp only [sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,sum_const,nsmul_eq_mul,
    hub_mass o i S hs,hub_mass o i T ht]
  ring

theorem dense (o : Fin a) {g : ℝ} (hg : 0 < g) (ha : g*((a:ℝ)-1) ≤ 1) :
    Dense (row (b:=b)) (cpm (adj o) g) := by
  intro i S hs
  have hk : (S.card:ℝ) ≤ a := by
    rw [← card_row a i]
    exact_mod_cast card_le_card hs
  have h0 : 0 ≤ (S.card:ℝ) := Nat.cast_nonneg _
  have hi : (i,o) ∈ block row i := mem_own row (i,o)
  rw [sums o g i S S hs hs (Subset.refl _),sums o g i S _ hs (Subset.refl _) hs,
    ite_eq_left hi,card_row]
  by_cases e : (i,o) ∈ S
  · rw [ite_eq_left e]
    by_cases he : (S.card:ℝ) = a
    · rw [he]
    have hk1 : (S.card:ℝ)+1 ≤ a := by
      exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast lt_of_le_of_ne hk he : S.card < a))
    have hv : 0 ≤ 1-g*(S.card:ℝ) := by nlinarith
    linarith [mul_nonneg (sub_nonneg.mpr hk) hv]
  · rw [ite_eq_right e]
    have hv : 0 ≤ 1-g*((a:ℝ)-S.card) ∨ (S.card:ℝ) = 0 := by
      by_cases hh : S.card = 0
      · right; simp [hh]
      have h1 : 1 ≤ (S.card:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
      left; nlinarith
    rcases hv with h|h
    · linarith [mul_nonneg h0 h]
    · rw [h]; linarith

theorem stable_rows (o : Fin a) {g : ℝ} (hg : 0 < g) (ha : g*((a:ℝ)-1) ≤ 1)
    (hb : 1 ≤ g*(a:ℝ)) : SubsetOptimal (row (b:=b)) (cpm (adj o) g) := by
  refine ⟨dense o hg ha,?_⟩
  intro i j hij S hs
  apply le_trans _ (sub_nonneg.mpr (dense o hg ha i S hs))
  refine sum_nonpos fun u hu => ?_
  have h : u.1 ≠ j := by
    have e : u.1 = i := (mem_filter.mp (hs hu)).2
    exact e ▸ hij
  rw [sum_row]
  have e : ∀ k : Fin a, cpm (adj o) g u (j,k) =
      (if u.2 = k then (1:ℝ) else 0) - g := by
    intro k
    have hn : u ≠ (j,k) := fun he => h (congrArg Prod.fst he)
    simp [cpm,adj,h,hn]
  simp only [e,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin]
  linarith

theorem rows_value (o : Fin a) (g : ℝ) :
    score (row (b:=b)) (cpm (adj o) g) = b*((a:ℝ)-1)*(2-g*a) := by
  have h : ∀ i : Fin b, cut (cpm (adj o) g) (block row i) (block row i) =
      ((a:ℝ)-1)*(2-g*a) := by
    intro i
    have hi : (i,o) ∈ block row i := mem_own row (i,o)
    rw [sums o g i _ _ (Subset.refl _) (Subset.refl _) (Subset.refl _),
      ite_eq_left hi,card_row]; ring
  simp only [score_fibres,h,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

theorem columns_value (o : Fin a) (g : ℝ) :
    score (col (b:=b)) (cpm (adj o) g) = (a:ℝ)*b*(b-1:ℝ)*(1-g) := by
  have e : ∀ i j : Fin b, ∀ k : Fin a, cpm (adj o) g (i,k) (j,k) =
      (1-g) - if i = j then 1-g else 0 := by
    intro i j k
    by_cases h : i = j
    · subst j; simp [cpm,(simple (b:=b) o).2.2]
    · simp [cpm,adj,h]
  simp only [score_fibres,cut,sum_col,e,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  ring

theorem star_gap (o : Fin a) (b : ℕ) {g : ℝ} (ha : 2 ≤ (a:ℝ)) (hb : 1 ≤ g*(a:ℝ)) :
    ((b:ℝ)-1)*score (row (b:=b)) (cpm (adj o) g) ≤
      score (col (b:=b)) (cpm (adj o) g) := by
  rw [rows_value,columns_value]
  have e : 0 ≤ (a-2:ℝ)*(g*(a:ℝ)-1) :=
    mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have h : 0 ≤ (b:ℝ)*((b:ℝ)-1) := by
    by_cases h0 : b = 0
    · simp [h0]
    have h1 : 1 ≤ (b:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    nlinarith
  linarith [mul_nonneg e h]

/-- A uniform family of actual simple graphs. The row count b is free.
    The witness width is always less than 2/g. -/
theorem varying (g : ℝ) (hg : 0 < g) (hg1 : g < 1) (b : ℕ) (hb : 1 < b) :
    ∃ a : ℕ, ∃ o : Fin a, (a:ℝ)*g < 2 ∧
      SubsetOptimal (row (b:=b)) (cpm (adj o) g) ∧
      0 < score (row (b:=b)) (cpm (adj o) g) ∧
      ((b:ℝ)-1)*score (row (b:=b)) (cpm (adj o) g) ≤
        score (col (b:=b)) (cpm (adj o) g) := by
  let a := ⌈1/g⌉₊
  have hl : 1 ≤ (a:ℝ)*g := (div_le_iff₀ hg).mp (Nat.le_ceil _)
  have hu : ((a:ℝ)-1)*g < 1 := by
    apply (lt_div_iff₀ hg).mp
    linarith [show (a:ℝ) < 1/g+1 from Nat.ceil_lt_add_one (by positivity)]
  have h1 : 1 < (a:ℝ) := by nlinarith
  have h2 : 2 ≤ a := Nat.succ_le_of_lt (by exact_mod_cast h1 : 1 < a)
  let o : Fin a := ⟨0,by omega⟩
  refine ⟨a,o,by linarith,stable_rows o hg (by linarith) (by linarith),?_,
    star_gap o b (by exact_mod_cast h2) (by linarith)⟩
  rw [rows_value]
  have h0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  exact mul_pos (mul_pos h0 (by linarith)) (by linarith)

end Leiden.Star
