module

public import LeidenQuality.Orders
public import LeidenQuality.Matching

@[expose] public section

/-! A private independent pool per colour class.
The event keeps every distinguished vertex out of the first d
positions within its class. -/
noncomputable section
open Finset
namespace Leiden.Leaves
variable {k d L : ℕ}

def poolEvent (C : Fin d → Fin k → Fin (d+L)) (π : Order k (d+L)) : ℕ :=
  if ∀ j, favorable d π (C j) = 1 then 1 else 0

theorem early_pool (C : Fin d → Fin k → Fin (d+L)) (π : Order k (d+L))
    (h : poolEvent C π = 1) (j : Fin d) (i : Fin k) :
    d ≤ (earlier π i (C j i)).card := by
  unfold poolEvent at h
  split_ifs at h with hh
  have e := hh j
  unfold favorable at e
  split_ifs at e with he
  exact he i

/-- The fraction of failing permutations is at most k d²/(d+L),
    for k colour classes with d centres and L pool vertices each. -/
theorem pool_bound (C : Fin d → Fin k → Fin (d+L)) (hm : 0 < (d:ℝ)+L) :
    (Fintype.card (Order k (d+L)):ℝ) * (1 - (k:ℝ)*d^2/((d:ℝ)+L)) ≤
      ∑ π, (poolEvent C π:ℝ) := by
  let m : ℝ := (d:ℝ)+L
  let N : ℝ := Fintype.card (Order k (d+L))
  have hn : 0 ≤ N := Nat.cast_nonneg _
  have hc : ∀ j, (∑ π, (1-(favorable d π (C j):ℝ))) ≤ N*((k:ℝ)*d/m) := by
    intro j
    have hcount : m^k*(∑ π, (favorable d π (C j):ℝ)) = N*(L:ℝ)^k := by
      unfold N m
      exact_mod_cast order_count (C j)
    have he : 1-(d:ℝ)/m = (L:ℝ)/m := by
      have hm' : 0 < m := hm
      field_simp
      unfold m; ring
    have hs := success k (show 0 ≤ (d:ℝ)/m from div_nonneg (Nat.cast_nonneg _) hm.le)
      ((div_le_one hm).mpr (by simp))
    rw [he,div_pow] at hs
    have hpos : 0 < m^k := pow_pos hm k
    have hf : N*((L:ℝ)^k/m^k) = ∑ π, (favorable d π (C j):ℝ) := by
      rw [← mul_div_assoc,div_eq_iff hpos.ne']; linarith
    have hh := mul_le_mul_of_nonneg_left hs hn
    rw [hf] at hh
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
    change N - _ ≤ _
    rw [mul_div_assoc]
    linarith
  have he : ∀ π, 1-(poolEvent C π:ℝ) ≤ ∑ j, (1-(favorable d π (C j):ℝ)) := by
    intro π
    have h0 : ∀ j, 0 ≤ 1-(favorable d π (C j):ℝ) := by
      intro j; unfold favorable; split_ifs <;> norm_num
    by_cases e : ∀ j, favorable d π (C j) = 1
    · simp only [poolEvent,ite_eq_left e,Nat.cast_one,sub_self]
      exact sum_nonneg (fun j _ => h0 j)
    · rw [poolEvent,ite_eq_right e]
      obtain ⟨j,hj⟩ := not_forall.mp e
      have hz : favorable d π (C j) = 0 := by
        unfold favorable at *; split_ifs at * <;> simp_all
      apply le_trans _ (single_le_sum (fun j _ => h0 j) (mem_univ j))
      rw [hz]
  have h := sum_le_sum (s := univ) fun π _ => he π
  rw [sum_comm (f := fun π j => 1-(favorable d π (C j):ℝ))] at h
  have h' := h.trans (sum_le_sum fun j _ => hc j)
  rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h'
  unfold N m at h'
  simp only [div_eq_mul_inv] at h' ⊢
  linarith

/-- Count recurrence during the forced first d pool visits. -/
def takePool (g : ℝ) (d : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => let u := takePool g d n
           if u < d ∧ 0 < 1-g ∧ 1-2*g < 1-g then u+1 else u

theorem takePool_eq {g : ℝ} (h : 1/2 ≤ g) (hg : g < 1) (d n : ℕ) :
    takePool g d n = min n d := by
  induction n with
  | zero => simp [takePool]
  | succ n ih =>
    rw [takePool,ih]
    simp only [show 0 < 1-g by linarith,show 1-2*g < 1-g by linarith,and_true]
    split <;> omega

theorem pool_scores {g : ℝ} (hg : 1/2 ≤ g) (hg' : g < 1)
    {t B : ℝ} (ht : 0 < t) (hB : 0 < B) (hd : 2 ≤ (1-g)*t) :
    ((1-g)*t*B)/(((1-g)*t*B*(t*B-1) - t*B*(B-1))/2) ≤ 4/(t*B) := by
  have h1 : (1-g)*t*B*(t*B-1)-t*B*(B-1) ≥ (1-g)*t*B*(t*B)/2 := by
    have h2 := mul_le_mul_of_nonneg_left hd (show 0 ≤ t*B*B by positivity)
    have h3 : 0 ≤ g*(t*B) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hpos : 0 < ((1-g)*t*B*(t*B-1) - t*B*(B-1))/2 := by
    have h0 : 0 < 1-g := by linarith
    linarith [show 0 < (1-g)*t*B*(t*B)/2 by positivity]
  rw [div_le_div_iff₀ hpos (by positivity)]
  linarith
end Leiden.Leaves
