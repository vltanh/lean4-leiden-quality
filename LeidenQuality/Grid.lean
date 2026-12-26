module

public import LeidenQuality.Base

@[expose] public section
/-! Grid graphs in cell counts. The penalty z is the resolution times the
    number of columns. The unit of score is 2a times ordinary CPM. -/
noncomputable section
open Finset
namespace Leiden.Grid
variable {a b : ℕ}
abbrev Row (a : ℕ) := Fin a → ℝ
abbrev Table (b a : ℕ) := Fin b → Row a

def mass (x : Row a) := ∑ j, x j
def dot (x y : Row a) := ∑ j, x j * y j
def varA (x : Row a) := (a:ℝ) * dot x x - mass x ^ 2
def cross (z : ℝ) (x y : Row a) := (a:ℝ) * dot x y - z * mass x * mass y
def within (z : ℝ) (x : Row a) :=
  ((a:ℝ)-z) * mass x ^ 2 - (a:ℝ) * dot x x + z * mass x

lemma variance (x : Row a) : 0 ≤ varA x := by
  have h : 0 ≤ ∑ i, ∑ j, (x i - x j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  simp only [sub_sq] at h
  simp only [sq, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum, ← sum_mul] at h
  unfold varA dot mass
  linarith

lemma dot_le_mass {x y : Row a} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j) :
    dot x y ≤ mass x * mass y := by
  unfold dot mass
  rw [sum_mul]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (single_le_sum (fun j _ => hy j) hi) (hx i)

lemma dot_le_cap {x : Row a} {t : ℝ} (hx : ∀ j, 0 ≤ x j) (ht : ∀ j, x j ≤ t) :
    dot x x ≤ t * mass x := by
  unfold dot mass
  rw [mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ht i) (hx i)

lemma spread_le {x : Row a} {t : ℝ} (hx : ∀ j, 0 ≤ x j) (ht : ∀ j, x j ≤ t) :
    varA x ≤ ((a:ℝ)-1)*t*mass x := by
  have h := dot_le_cap hx ht
  have h' := dot_le_mass hx hx
  by_cases h0 : a = 0
  · subst a
    simp [varA,mass]
  have ha : 1 ≤ (a:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  unfold varA
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr h)]

lemma pair {x y : Row a} {z : ℝ} (hx : ∀ j, 0 ≤ x j) (hy : ∀ j, 0 ≤ y j)
    (hz : 1 ≤ z) (hza : z ≤ (a:ℝ)) :
    2*((a:ℝ)-1)*cross z x y ≤ ((a:ℝ)-z)*(varA x + varA y) := by
  have hv := variance (fun i => x i - y i)
  have e : varA (fun i => x i - y i) =
      varA x + varA y - 2*((a:ℝ)*dot x y - mass x*mass y) := by
    have h : ∀ i, (x i - y i)*(x i - y i) =
        x i*x i + y i*y i - 2*(x i*y i) := by intro i; ring
    simp only [varA,dot,mass,h,sum_sub_distrib,sum_add_distrib, ← mul_sum]
    ring
  rw [e] at hv
  have hm := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (sub_nonneg.mpr hz))
    (sub_nonneg.mpr (dot_le_mass hx hy))
  unfold cross
  linarith [mul_nonneg (sub_nonneg.mpr hza) hv]

def spread (X : Table b a) := ∑ i, varA (X i)
def size (X : Table b a) := ∑ i, mass (X i)
def between (z : ℝ) (X : Table b a) :=
  ∑ i, ∑ j, if i = j then 0 else cross z (X i) (X j)
def value (z : ℝ) (X : Table b a) := (∑ i, within z (X i)) + between z X

lemma off_sum (f : Fin b → ℝ) :
    (∑ i, ∑ j, if i = j then (0:ℝ) else f i + f j) =
      2*((b:ℝ)-1)*∑ i, f i := by
  have e : ∀ i j, (if i = j then (0:ℝ) else f i + f j) =
      f i + f j - (if i = j then 2*f i else 0) := by
    intro i j
    split_ifs with h
    · rw [h]; ring
    · ring
  simp only [e,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,sum_ite_eq,mem_univ,ite_true,← mul_sum]
  ring

theorem cross_bound (X : Table b a) {z : ℝ} (hx : ∀ i j, 0 ≤ X i j)
    (hz : 1 ≤ z) (hza : z ≤ (a:ℝ)) :
    ((a:ℝ)-1)*between z X ≤ ((a:ℝ)-z)*((b:ℝ)-1)*spread X := by
  have e : 2*((a:ℝ)-1)*between z X ≤
      ((a:ℝ)-z)*(∑ i, ∑ j, if i = j then 0 else varA (X i) + varA (X j)) := by
    unfold between
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs
    · simp
    · exact pair (hx i) (hx j) hz hza
  rw [off_sum (fun i => varA (X i))] at e
  unfold spread
  linarith

/-- Inserting the table of chosen vertices costs the old cuts once
    and earns every unordered cross-row pair once. -/
def gain2 (z c : ℝ) (X : Table b a) := between z X - 2*c*spread X

theorem insertion (X : Table b a) {z c : ℝ} (hx : ∀ i j, 0 ≤ X i j)
    (ha : 1 < (a:ℝ)) (hz : 1 ≤ z) (hza : z ≤ (a:ℝ))
    (hc : ((a:ℝ)-z)*((b:ℝ)-1) ≤ 2*c*((a:ℝ)-1)) : gain2 z c X ≤ 0 := by
  have e := mul_le_mul_of_nonneg_right hc
    (show 0 ≤ spread X from sum_nonneg fun i _ => variance _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  unfold gain2
  linarith [cross_bound X hx hz hza]

lemma total_spread (X : Table b a) {t : ℝ} (hx : ∀ i j, 0 ≤ X i j)
    (ht : ∀ i j, X i j ≤ t) : spread X ≤ ((a:ℝ)-1)*t*size X := by
  unfold spread size
  rw [mul_sum]
  exact sum_le_sum fun i _ => spread_le (hx i) (ht i)

theorem global (X : Table b a) {t z c h : ℝ}
    (hx : ∀ i j, 0 ≤ X i j) (ht : ∀ i j, X i j ≤ t)
    (ha : 1 < (a:ℝ)) (hz : 1 ≤ z) (hza : z ≤ (a:ℝ))
    (hw : ∀ i, within z (X i) = h*mass (X i) - c*varA (X i))
    (hc : c*((a:ℝ)-1) ≤ ((a:ℝ)-z)*((b:ℝ)-1)) :
    value z X ≤ (h + (((a:ℝ)-z)*((b:ℝ)-1)-c*((a:ℝ)-1))*t)*size X := by
  have hh := mul_le_mul_of_nonneg_left (total_spread X hx ht) (sub_nonneg.mpr hc)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ha)
  have he : value z X = h*size X - c*spread X + between z X := by
    simp only [value,hw,sum_sub_distrib,← mul_sum,size,spread]
  rw [he]
  linarith [cross_bound X hx hz hza]

end Leiden.Grid
