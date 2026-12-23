import LeidenQuality.Realization
noncomputable section
open Finset
namespace Leiden.Grid
variable {a b t : ℕ}

abbrev Selection (b a t : ℕ) := Fin b → Fin a → Fin t → Bool

def insertRows (S : Selection b a t) (i : Fin b) (j : Fin a) (v : Fin t) :=
  if S i j v then none else some i

lemma inserted (S : Selection b a t) (z : ℝ) :
    objective z (insertRows S) - objective z (rows b a t) =
      change z t (count S true) := by
  have en : count (insertRows S) none = count S true := by
    funext i j
    refine sum_congr rfl fun v _ => ?_
    cases h : S i j v <;> simp [insertRows,h]
  have es : ∀ k, count (insertRows S) (some k) =
      fun i => if i = k then rest t (count S true k) else fun _ => 0 := by
    intro k; funext i j
    by_cases h : i = k
    · subst i; rw [if_pos rfl]
      have he : ∀ v, (if insertRows S k j v = some k then (1:ℝ) else 0) =
          1 - if S k j v = true then 1 else 0 := by
        intro v; cases hv : S k j v <;> simp [insertRows,hv]
      simp only [count,he,sum_sub_distrib,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one,rest]
    · rw [if_neg h]
      refine sum_eq_zero fun v _ => ?_
      cases hv : S i j v <;> simp [insertRows,hv,h]
  rw [rows_eq,objective,Fintype.sum_option,en]
  simp only [es,isolated_row,change,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem no_insertion (ha : 2 ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*a-1)
    (S : Selection b a t) :
    objective (a-1:ℝ) (insertRows S) ≤ objective (a-1:ℝ) (rows b a t) := by
  rw [← sub_nonpos,inserted]
  exact prism_insertions _ (fun i j => (count_bounds S true i j).1) ha hb

theorem prism_gap (hb : (b:ℝ) = 2*a-1) :
    objective (a-1:ℝ) (cols b a t) =
    ((t:ℝ)+1)*objective (a-1:ℝ) (rows b a t) := by
  rw [cols_eq,rows_eq,prism_exact_ratio _ hb]

/-- Every subset move from one row is an insertion. At most two
    rows are nonempty and, of these, at most one is partial. -/
def sparseMove (S : Selection b a 1) (i : Fin b) :=
    ∀ j, j ≠ i → (∀ x v, S j x v = false) ∨ (∀ x v, S j x v = true)

theorem no_subset {z : ℝ} (hz : 1 ≤ z) (hza : z ≤ a)
    (S : Selection b a 1) (i : Fin b) (hs : sparseMove S i) :
    objective z (insertRows S) ≤ objective z (rows b a 1) := by
  let X := count S true
  have ht : ∀ j, j ≠ i → X j = full a 0 ∨ X j = full a 1 := by
    intro j hj; rcases hs j hj with e|e
    · left; funext x; simp [X,count,e,full]
    · right; funext x; simp [X,count,e,full]
  have non : ∀ j, 0 ≤ mass (X j) :=
    fun j => sum_nonneg fun k _ => (count_bounds S true j k).1
  have hn : ∀ j k, j ≠ k → k ≠ i → cross z (X j) (X k) ≤ 0 := by
    intro j k _ hk
    rcases ht k hk with h|h
    · simp [h,cross,dot,full,mass]
    · rw [h]
      have h1 : mass (full a 1) = a := by simp [mass,full]
      have h2 : dot (X j) (full a 1) = mass (X j) := by simp [mass,dot,full]
      rw [cross,h1,h2]
      linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hz) (non j)) (Nat.cast_nonneg (α := ℝ) a)]
  have he : between z X ≤ 0 := by
    refine sum_nonpos fun j _ => sum_nonpos fun k _ => ?_
    split_ifs with h
    · exact le_rfl
    by_cases e : k = i
    · have h' := hn k j (Ne.symm h) (by subst k; exact h)
      have hd : dot (X k) (X j) = dot (X j) (X k) :=
        sum_congr rfl fun _ _ => mul_comm _ _
      unfold cross at *
      rw [hd] at h'
      linarith
    · exact hn j k h e
  rw [← sub_nonpos,inserted,Nat.cast_one, change_eq _ (c := (a:ℝ)-z)]
  · exact sub_nonpos.mpr (he.trans (mul_nonneg (by linarith)
      (sum_nonneg fun _ _ => variance _)))
  · intro j; unfold varA; rw [binary_dot _ (count_binary S true j)]; ring

theorem no_factor (g ε : ℝ) (hg : 0 < g) (hg1 : g < 1) (he : 0 < ε) :
    ∃ a b : ℕ, (1:ℝ) < a ∧ (a:ℝ) ≤ b ∧
      (∀ S : Selection b a 1, ∀ i, sparseMove S i →
        objective (g*a) (insertRows S) ≤ objective (g*a) (rows b a 1)) ∧
      (∀ p : Fin b → Fin a → Fin 1 → Fin (b*a),
        objective (g*a) p ≤ objective (g*a) (cols b a 1)) ∧
      0 < objective (g*a) (rows b a 1) ∧
      objective (g*a) (rows b a 1) < ε * objective (g*a) (cols b a 1) := by
  obtain ⟨a,ha⟩ := exists_nat_gt (1/g)
  have hz := (div_lt_iff₀ hg).mp ha
  have ha' : 1 < (a:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
  have hza : g*a < (a:ℝ) := by nlinarith
  obtain ⟨b,hb⟩ := exists_nat_gt (max (a:ℝ) (((a:ℝ)-1)/ε+1))
  have hb' := (max_lt_iff.mp hb).1
  have hh := (max_lt_iff.mp hb).2
  have hgap := (div_lt_iff₀ he).mp (show ((a:ℝ)-1)/ε < (b:ℝ)-1 by linarith)
  have hg' : 1 ≤ g*(a:ℝ) := by linarith
  refine ⟨a,b,ha',hb'.le,fun S i hs => no_subset hg' hza.le S i hs,
    fun p => rook_optimal p ha' hg' hza.le hb'.le, ?_, ?_⟩
  · rw [rows_eq]
    simp only [within,dot,mass,full,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_one]
    have hp : 0 < (b:ℝ)*a*(a-1:ℝ)*((a:ℝ)-g*a) :=
      mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)
    linarith
  · rw [rows_eq,cols_eq]
    simp only [column_value,within,dot,mass,full,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,Nat.cast_one]
    have hp : 0 < (b:ℝ)*a*((a:ℝ)-g*a) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    linarith [mul_lt_mul_of_pos_left hgap hp]
end Leiden.Grid
