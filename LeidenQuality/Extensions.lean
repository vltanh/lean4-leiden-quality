module

public import LeidenQuality.Star
public import LeidenQuality.Leaves

@[expose] public section

noncomputable section
namespace Leiden.Leaves
/-- Extra quality of ℓ private leaves when one block already contains
    k≥1 core vertices. e counts the leaves whose owner is present. -/
def extra (g k ℓ e : ℝ) := e - g*k*ℓ - g*ℓ*(ℓ-1)/2

/-- k−1 is represented by u. Insert the owner leaves up to total
    block size r+1, and none if the block is already larger. -/
theorem core_bonus {g : ℝ} {r : ℕ} (h : Threshold g r) (u l : ℕ)
    (e : ℝ) (he : e ≤ l) :
    extra g ((u:ℝ)+1) l e ≤ extra g ((u:ℝ)+1) ((r-u:ℕ):ℝ) ((r-u:ℕ):ℝ) := by
  unfold extra
  by_cases hu : u ≤ r
  · rw [Nat.cast_sub hu]
    have hm := star_max h (u+l)
    unfold star at hm
    rw [Nat.cast_add] at hm
    linarith
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hu),Nat.cast_zero]
    have h1 : 1 ≤ g*((u:ℝ)+1) := by
      have h2 : (r:ℝ) ≤ u := by exact_mod_cast (le_of_not_ge hu)
      nlinarith [h.after,h.hg]
    have hl : 0 ≤ (l:ℝ)*((l:ℝ)-1) := by
      by_cases h0 : l = 0
      · simp [h0]
      have h2 : 1 ≤ (l:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
      nlinarith
    linarith [mul_nonneg h.hg.le hl,mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (α := ℝ) l)]

theorem bonus_cap {g : ℝ} {r : ℕ} (h : Threshold g r) (u l : ℕ) (e : ℝ)
    (he : e ≤ l) : extra g ((u:ℝ)+1) l e ≤ star g r := by
  have hm := star_max h l
  unfold extra star at *
  linarith [mul_nonneg (mul_nonneg h.hg.le (Nat.cast_nonneg (α := ℝ) u))
    (Nat.cast_nonneg (α := ℝ) l)]
end Leiden.Leaves

namespace Leiden.Sharp

/-- Floor loss in the arbitrary-order padding of the grid of stars. -/
theorem padded {g n a b : ℝ} (hg : 0 < g) (hn : 8 ≤ g*n) (ha : g*a < 2)
    (hb : n < a*(b+1)) (hb0 : 0 ≤ b) :
    1/(b-1) ≤ 4/(g*n) := by
  have hh : g*n < 2*(b+1) := by
    linarith [mul_lt_mul_of_pos_left hb hg,mul_lt_mul_of_pos_right ha (by linarith : 0 < b+1)]
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

/-- A path row in a linear incidence structure. Any proper cut
    has an edge and every pair of rows shares at most one link. -/
theorem path_transfer {g a x e f : ℝ} (hg : 0 < g)
    (hw : g*a^2 < 4) (hx : 0 < x) (he : 1 ≤ e) (hf : f ≤ 1) :
    0 < e-g*x*(a-x) ∧ f-g*x*a < e-g*x*(a-x) := by
  constructor
  · linarith [mul_nonneg hg.le (sq_nonneg (a-2*x))]
  · linarith [mul_pos hg (sq_pos_of_pos hx)]

/-- The sparse example uses d rows of width a, a hub and a path
    through the other vertices. Each column has T extra independent
    vertices adjacent to its d original vertices. -/
theorem sparse_columns {g d T : ℝ} (hg : 0 < g) (hg' : g ≤ 1/4) (hd : 3 ≤ d)
    (lo : d/g-1 ≤ d+T) (hi : d+T ≤ d/g) :
    d^2/(8*g) ≤ d*T - g*(d+T)*(d+T-1)/2 := by
  have h1 : d^2/g-d-d^2 ≤ d*T := by
    have e : d*(d/g) = d^2/g := by ring
    linarith [mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ d)]
  have h2 : g*(d+T) ≤ d := by linarith [(le_div_iff₀ hg).mp hi]
  have h3 : 0 ≤ d+T := by
    have e : 1 ≤ d/g := (le_div_iff₀ hg).mpr (by linarith)
    linarith
  have h4 : g*(d+T)*(d+T-1) ≤ d^2/g := by
    linarith [mul_le_mul_of_nonneg_right h2 h3, mul_le_mul_of_nonneg_left hi
      (by linarith : 0 ≤ d), mul_nonneg hg.le h3, show d*(d/g) = d^2/g by ring]
  have h5 : d+d^2 ≤ 3/8*(d^2/g) := by
    rw [← mul_div_assoc,le_div_iff₀ hg]
    have h6 : 0 ≤ d+d^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hg' h6]
  rw [show d^2/(8*g) = (d^2/g)/8 by ring]
  linarith

theorem sparse_ratio {g d t R C : ℝ} (hg : 0 < g) (hd : 0 < d) (ht : 0 < t)
    (hr : R ≤ 2*d*t) (hc : t*(d^2/(8*g)) ≤ C) : R/C ≤ 16*g/d := by
  have h : 0 < C := lt_of_lt_of_le (by positivity) hc
  rw [div_le_div_iff₀ h hd]
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hc
  linarith [mul_le_mul_of_nonneg_right hr hd.le]
end Leiden.Sharp
