module

public import LeidenQuality.Base

@[expose] public section
noncomputable section
namespace Leiden
open Finset
namespace Moves
/-- Gain for a row fragment of size x entering an empty bin (d=e=0)
    or a row of size d with e incident links. -/
def gain (g w a x d e : ℝ) := e - g*x*d - (w-g)*x*(a-x)

theorem rook {g w a x : ℝ} (hg : g ≤ w) (hga : 1 ≤ g*a)
    (hx : 0 ≤ x) (hxa : x ≤ a) :
    gain g w a x 0 0 ≤ 0 ∧ gain g w a x a x ≤ 0 := by
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hg) hx) (sub_nonneg.mpr hxa)
  unfold gain
  constructor <;> linarith [mul_le_mul_of_nonneg_left hga hx]

theorem weighted_choice {g w k d e : ℝ} (hg : 0 < g) (hg1 : g < 1) (hw : 1 < w)
    (hk : 1 ≤ k) (hd : 1 ≤ d) (he : e ≤ 1) :
    e-g*d < (w-g)*k := by
  nlinarith

/-- After the first seed pair all remaining singletons in a row
    strictly prefer its growing cluster, including at unit weight. -/
theorem seed {g w k d e : ℝ} (hg : 0 < g) (hg1 : g < 1) (hw : 1 ≤ w)
    (hk : 2 ≤ k) (hd : 1 ≤ d) (he : e ≤ 1) :
    e-g*d < (w-g)*k := by
  nlinarith [mul_nonneg (show 0 ≤ w-g by linarith) (show 0 ≤ k-2 by linarith)]

theorem column_comparison {g w a b n : ℝ} (hg : g < 1) (hb : 1 < b) (hn : 0 < n) :
    ((w-g)*n*(a-1)/2) / ((1-g)*n*(b-1)/2) =
      (w-g)*(a-1)/((1-g)*(b-1)) := by
  have hg' : 0 < 1-g := by linarith
  have hb' : 0 < b-1 := by linarith
  field_simp

/-- Theorem 14, measured against the exact optimum on rook graphs. -/
theorem tight {g a b n : ℝ} (hg : g < 1) (hb : 1 < b) (hn : 0 < n) :
    let row := (1-g)*n*(a-1)/2
    let col := (1-g)*n*(b-1)/2
    (col-row)/col = 1-(a-1)/(b-1) := by
  dsimp
  have hg' : 0 < 1-g := by linarith
  have hb' : 0 < b-1 := by linarith
  field_simp
end Moves

namespace Modularity
/-- Shares are fractions of total volume, E gives directed edge shares.
    Diagonal entries include both orientations of internal edges. -/
theorem floor {I : Type} [Fintype I] [DecidableEq I] (x : I → ℝ) (E : I → I → ℝ)
    (ρ : ℝ) (mass : ∑ i, x i = 1) (edges : (∑ i, ∑ j, E i j) = 1)
    (sep : ∀ i j, i ≠ j → E i j ≤ ρ*x i*x j) :
    1-ρ ≤ ∑ i, (E i i - ρ*x i*x i) := by
  have e : (∑ i, ∑ j, (E i j - ρ*x i*x j)) ≤
      ∑ i, ∑ j, if i = j then E i i - ρ*x i*x i else 0 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs with h
    · subst j; exact le_rfl
    · exact sub_nonpos.mpr (sep i j h)
  simpa only [sum_sub_distrib,← mul_sum,← sum_mul,edges,mass,mul_one,
    sum_ite_eq,mem_univ,ite_true] using e

/-- Cut in a perfect matching between two equal cells. -/
theorem matching {s u t p e : ℝ} (ht : 0 < t) (hs : 0 ≤ s) (hs' : s ≤ t)
    (hu : 0 ≤ u) (hu' : u ≤ t) (hp : p*t ≤ 1) (he : |s-u| ≤ e) :
    t*(p*(s*(t-u)+u*(t-s))-e) ≤ s*(t-s)+u*(t-u) := by
  have hh := mul_le_mul_of_nonneg_right hp
    (add_nonneg (mul_nonneg hs (sub_nonneg.mpr hu')) (mul_nonneg hu (sub_nonneg.mpr hs')))
  have h1 := (abs_le.mp he).1
  have h2 := (abs_le.mp he).2
  by_cases h : s ≤ u
  · linarith [mul_nonneg ht.le (by linarith : 0 ≤ e-(u-s)),
      mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ t-(u-s) by linarith)]
  · linarith [mul_nonneg ht.le (by linarith : 0 ≤ e-(s-u)),
      mul_nonneg (show 0 ≤ s-u by linarith) (show 0 ≤ t-(s-u) by linarith)]

/-- Row density from summing matching deficits. D is the sum of
    intracluster split products, L is the total intercell deficit. -/
theorem row_cut {k t p D L : ℝ} (ht : 0 < t) (hk : k ≤ t)
    (hp : p*t ≤ 1) (hd : 0 ≤ D) (hl : t*L ≤ (k-1)*D) :
    0 ≤ (1-p)*D-L := by
  apply nonneg_of_mul_nonneg_right _ ht
  linarith [mul_le_mul_of_nonneg_right (show k-1 ≤ t*(1-p) by linarith) hd]

theorem target {k t p x : ℝ} (hx : 0 ≤ x) (h : k-1 ≤ p*k*t) :
    x*(k-1)-p*x*(k*t) ≤ 0 := by
  linarith [mul_le_mul_of_nonneg_left h hx]

/-- Rounding window for d. -/
theorem window {k d ρ : ℝ} (hk : 2 ≤ k) (hr : 0 < ρ) (hr1 : ρ < 1)
    (lo : k*(k-1) < ρ*d) (hi : ρ*d ≤ k*(k-1)+2*ρ) :
    k-1 < (ρ*d/k^2)*k ∧ ρ*d/k^2 < 1 := by
  have h : 0 < k^2 := by nlinarith
  rw [div_mul_eq_mul_div,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor
  · linarith [mul_lt_mul_of_pos_right lo (by linarith : 0 < k)]
  · linarith

/-- Finite bounds for the two modularities. -/
theorem sandwich {k d ρ : ℝ} (hk : 2 ≤ k) (hd : 0 < d) (hr : 0 < ρ) (hr1 : ρ < 1)
    (lo : k*(k-1) < ρ*d) (hi : ρ*d ≤ k*(k-1)+2*ρ) :
    let R := 1-(k-1)^2/d-ρ/k
    let C := 1-(k-1)/d-ρ/k
    1-ρ ≤ R ∧ R ≤ 1-ρ+2/d ∧ 1-2*ρ/k ≤ C := by
  dsimp
  have h : 0 < k := by linarith
  constructor
  · field_simp
    linarith [mul_nonneg (sub_nonneg.mpr lo.le) (show 0 ≤ k-1 by linarith)]
  constructor
  · field_simp
    linarith [mul_nonneg (show 0 ≤ k-1 by linarith)
      (show 0 ≤ k*(k-1)+2-ρ*d by linarith)]
  · field_simp
    linarith

theorem zero_rook {b : ℝ} (hb : 2 < b) :
    (2-1)/b-1/b = 0 ∧ 0 < (b-1)/b-1/2 := by
  have h : 0 < b := by linarith
  constructor
  · ring
  · field_simp; linarith
end Modularity
end Leiden
