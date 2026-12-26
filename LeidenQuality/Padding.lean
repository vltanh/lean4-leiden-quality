module

public import LeidenQuality.Extensions

@[expose] public section

/-! Uniform finite bounds for the star construction.
The width is the ceiling of the reciprocal resolution. Unused vertices
are singletons in the row and column partitions. -/

noncomputable section
namespace Leiden.Sharp

/-- The two-row case uses the exact comparison between rows and columns.
The reciprocal height bound alone does not account for the padding. -/
theorem two_rows {a n g : ℝ} (ha : 3 ≤ a) (hg : 0 < g) (hl : 1 ≤ g*a)
    (hu : g*(a-1) ≤ 1) (hn : n ≤ 3*a-1) :
    (1+g*n)*(a-1)*(2-g*a) ≤ 4*a*(1-g) := by
  let e := g*a-1
  have he : 0 ≤ e := sub_nonneg.mpr hl
  have ap : 0 < a := by linarith
  have gp : g ≤ 1/2 := by linarith [mul_le_mul_of_nonneg_left ha hg.le]
  have nz : 0 ≤ (a-1)*(2-g*a) := mul_nonneg (by linarith) (by linarith)
  have quad : 0 ≤ (a-1) + a*(a-5)*e + (3*a-1)*(a-1)*e^2 := by
    have h1 : -2*a*e ≤ a*(a-5)*e := mul_le_mul_of_nonneg_right (by nlinarith) he
    have h2 : 2*a*e^2 ≤ (3*a-1)*(a-1)*e^2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg e)
    linarith [mul_nonneg ap.le (sq_nonneg (2*e-1))]
  apply le_trans (b := (1+g*(3*a-1))*(a-1)*(2-g*a))
  · linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn hg.le) nz]
  apply le_of_mul_le_mul_left _ ap
  unfold e at quad
  linarith

/-- Ratio of the star rows to the columns when at least two rows fit. -/
def starRatio (g a b : ℝ) := (a-1)*(2-g*a)/(a*(b-1)*(1-g))

/-- The order bound for the star grid at every height where it is used. -/
theorem padded_stars {g n a b : ℝ} (hg : 0 < g) (hg1 : g < 1)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hl : 1 ≤ g*a) (hu : g*(a-1) ≤ 1)
    (hn : 0 ≤ n) (hi : n ≤ a*(b+1)-1) (cases : 3 ≤ b ∨ b = 2 ∧ 3 ≤ a) :
    starRatio g a b ≤ 4/(1+g*n) := by
  have hp : 0 < a*(b-1)*(1-g) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  rw [starRatio,div_le_div_iff₀ hp (by positivity)]
  rcases cases with h|⟨rfl,h⟩
  · have h1 : 1+g*n ≤ 2*(b+1) := by
      linarith [mul_le_mul_of_nonneg_left hi hg.le,
        mul_le_mul_of_nonneg_right hu (show 0 ≤ b+1 by linarith),
        mul_le_mul_of_nonneg_right hg1.le (show 0 ≤ b by linarith)]
    have h2 : (a-1)*(2-g*a) ≤ a*(1-g) := by
      linarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hl)]
    have h3 : 1+g*n ≤ 4*(b-1) := by linarith
    linarith [mul_le_mul h2 h3 (by positivity) (mul_nonneg (by linarith) (by linarith))]
  · linarith [two_rows h hg hl hu (show n ≤ 3*a-1 by linarith)]

/-- The finite comparison uses an optimum when fewer than two rows fit,
the central edge of a double star at width and height two, and the
star grid otherwise. -/
def paddingRatio (g : ℝ) (a b : ℕ) :=
  if b ≤ 1 then 1 else if a = 2 ∧ b = 2 then 1/2 else starRatio g a b

theorem padded_ratio (n : ℕ) {g : ℝ} (hg : 0 < g) (hg1 : g < 1) :
    let a := ⌈1/g⌉₊
    paddingRatio g a (n/a) ≤ 4/(1+g*n) := by
  let a := ⌈1/g⌉₊
  let b := n/a
  have hl : 1 ≤ g*(a:ℝ) := by linarith [(div_le_iff₀ hg).mp (Nat.le_ceil (1/g))]
  have hu : g*((a:ℝ)-1) ≤ 1 := by
    have h : (a:ℝ)-1 < 1/g := by linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/g)]
    linarith [(lt_div_iff₀ hg).mp h]
  have h1 : 1 < (a:ℝ) := by nlinarith
  have ha : 2 ≤ a := Nat.succ_le_of_lt (by exact_mod_cast h1 : 1 < a)
  have hap : 0 < a := by omega
  have hi : (n:ℝ) ≤ a*((b:ℝ)+1)-1 := by
    have h : n < (b+1)*a := (Nat.div_lt_iff_lt_mul hap).mp (Nat.lt_succ_self b)
    have h' : (n:ℝ)+1 ≤ ((b:ℝ)+1)*a := by exact_mod_cast h
    linarith
  change paddingRatio g a b ≤ _
  unfold paddingRatio
  split
  next hb =>
    rw [le_div_iff₀ (by positivity)]
    have hs : (b:ℝ) ≤ 1 := by exact_mod_cast hb
    have hn : (n:ℝ) ≤ 2*((a:ℝ)-1)+1 := by
      linarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) a)]
    linarith [mul_le_mul_of_nonneg_left hn hg.le]
  next hb =>
    split
    next eq =>
      rw [le_div_iff₀ (by positivity)]
      rw [eq.1,eq.2] at hi
      norm_num at hi
      have hn : (n:ℝ) ≤ 5 := by exact_mod_cast hi
      linarith [mul_le_mul_of_nonneg_left hn hg.le]
    next ne =>
      have hb' : 2 ≤ b := by omega
      apply padded_stars hg hg1 (by exact_mod_cast ha) (by exact_mod_cast hb') hl hu
        (Nat.cast_nonneg _) hi
      rcases (show 3 ≤ b ∨ b = 2 ∧ 3 ≤ a by omega) with h|⟨h,h'⟩
      · left; exact_mod_cast h
      · right; exact_mod_cast And.intro h h'

/-- The padded estimate with the actual signed scores on the grid.
The bound uses n, which may include additional singleton vertices. -/
theorem star_comparison {g : ℝ} (hg : 0 < g) (hg1 : g < 1) (n : ℕ)
    {a b : ℕ} (ha : a = ⌈1/g⌉₊) (hb : b = n/a) (rows : 2 ≤ b) (size : a ≠ 2 ∨ b ≠ 2)
    (o : Fin a) :
    SubsetOptimal (Star.row (b := b)) (cpm (Star.adj o) g) ∧
    0 < score (Star.row (b := b)) (cpm (Star.adj o) g) ∧
    0 < score (Star.col (b := b)) (cpm (Star.adj o) g) ∧
    score (Star.row (b := b)) (cpm (Star.adj o) g) /
      score (Star.col (b := b)) (cpm (Star.adj o) g) ≤ 4/(1+g*n) := by
  have hl : 1 ≤ g*(a:ℝ) := by rw [ha]; linarith [(div_le_iff₀ hg).mp (Nat.le_ceil (1/g))]
  have hu : g*((a:ℝ)-1) < 1 := by
    have h : (a:ℝ)-1 < 1/g := by rw [ha]; linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/g)]
    linarith [(lt_div_iff₀ hg).mp h]
  have h1 : 1 < (a:ℝ) := by nlinarith
  have hp : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  refine ⟨Star.stable_rows o hg hu.le hl,?_,?_,?_⟩
  · rw [Star.rows_value]
    exact mul_pos (mul_pos hp (by linarith)) (by linarith)
  · rw [Star.columns_value]
    have h2 : 2 ≤ (b:ℝ) := by exact_mod_cast rows
    exact mul_pos (mul_pos (mul_pos (by linarith) hp) (by linarith)) (by linarith)
  have h := padded_ratio n hg hg1
  dsimp only at h
  rw [← ha,← hb,paddingRatio,ite_eq_right (by omega),ite_eq_right (by omega),starRatio] at h
  rw [Star.rows_value,Star.columns_value]
  rw [show (a:ℝ)*b*(b-1:ℝ)*(1-g) = (b:ℝ)*(a*(b-1:ℝ)*(1-g)) by ring,
    mul_assoc (b:ℝ),mul_div_mul_left _ _ hp.ne']
  exact h

end Leiden.Sharp
