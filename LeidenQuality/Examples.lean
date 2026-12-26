module

public import LeidenQuality.Grid

@[expose] public section
noncomputable section
open Finset
namespace Leiden.Grid
variable {a b : ℕ}

def rest (t : ℝ) (x : Row a) : Row a := fun j => t - x j
def full (a : ℕ) (t : ℝ) : Row a := fun _ => t
def column (b : ℕ) (t : ℝ) (k : Fin a) : Table b a :=
  fun _ j => if j = k then t else 0

def change (z t : ℝ) (X : Table b a) :=
  value z X + ∑ i, (within z (rest t (X i)) - within z (full a t))

lemma cut_formula (x : Row a) (z t : ℝ) :
    within z x + within z (rest t x) - within z (full a t) =
    -2*(varA x + ((a:ℝ)-z-1)*mass x*((a:ℝ)*t-mass x)) := by
  have e : ∀ j, (t-x j)*(t-x j) = t*t - 2*t*x j + x j*x j := by intro j; ring
  simp only [within,rest,full,varA,mass,dot,e,sum_sub_distrib,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum]
  ring

theorem change_eq (X : Table b a) {z c t : ℝ}
    (hc : ∀ i, varA (X i) + ((a:ℝ)-z-1)*mass (X i)*((a:ℝ)*t-mass (X i)) =
          c*varA (X i)) : change z t X = gain2 z c X := by
  have hh : ∀ i, within z (X i) + within z (rest t (X i)) - within z (full a t) =
      -2*(c*varA (X i)) := by intro i; rw [cut_formula, hc]
  have e := sum_congr (s₁ := univ) rfl (fun i _ => hh i)
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum] at e
  unfold change gain2 value spread
  rw [sum_sub_distrib]
  linarith

lemma binary_dot (x : Row a) (h : ∀ j, x j = 0 ∨ x j = 1) : dot x x = mass x := by
  refine sum_congr rfl fun j _ => ?_
  rcases h j with e | e <;> simp [e]

theorem rook_insertions (X : Table b a) {z : ℝ} (hx : ∀ i j, X i j = 0 ∨ X i j = 1)
    (ha : 1 < (a:ℝ)) (hz : 1 ≤ z) (hza : z ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*a-1) :
    change z 1 X ≤ 0 := by
  rw [change_eq X (c := (a:ℝ)-z)]
  · apply insertion X _ ha hz hza
    · nlinarith [mul_nonneg (sub_nonneg.mpr hza) (sub_nonneg.mpr hb)]
    · intro i j; rcases hx i j with e | e <;> simp [e]
  · intro i
    unfold varA
    rw [binary_dot _ (hx i)]
    ring

theorem prism_insertions (X : Table b a) {t : ℝ} (hx : ∀ i j, 0 ≤ X i j)
    (ha : 2 ≤ (a:ℝ)) (hb : (b:ℝ) ≤ 2*a-1) : change (a-1:ℝ) t X ≤ 0 := by
  rw [change_eq X (c := 1)]
  · apply insertion X hx <;> linarith
  · intro i; ring

theorem rook_upper (X : Table b a) {z : ℝ} (hx : ∀ i j, X i j = 0 ∨ X i j = 1)
    (ha : 1 < (a:ℝ)) (hz : 1 ≤ z) (hza : z ≤ (a:ℝ)) (hb : (a:ℝ) ≤ b) :
    value z X ≤ ((a:ℝ)-z)*(b-1:ℝ)*size X := by
  have hw : ∀ i, within z (X i) =
      ((a:ℝ)-z)*(a-1:ℝ)*mass (X i) - ((a:ℝ)-z)*varA (X i) := by
    intro i
    unfold within varA
    rw [binary_dot _ (hx i)]
    ring
  have h0 : ∀ i j, 0 ≤ X i j := by intro i j; rcases hx i j with e | e <;> simp [e]
  have h1 : ∀ i j, X i j ≤ 1 := by intro i j; rcases hx i j with e | e <;> simp [e]
  have hh := global X h0 h1 ha hz hza hw
    (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hza))
  linarith

theorem prism_upper (X : Table b a) {t : ℝ} (hx : ∀ i j, 0 ≤ X i j)
    (ht : ∀ i j, X i j ≤ t) (ha : 2 ≤ (a:ℝ)) (hb : (a:ℝ) ≤ b) :
    value (a-1:ℝ) X ≤ ((a:ℝ)-1+((b:ℝ)-a)*t)*size X := by
  have hw : ∀ i, within (a-1:ℝ) (X i) =
      ((a:ℝ)-1)*mass (X i) - 1*varA (X i) := by intro i; unfold within varA; ring
  have hh := global X hx ht (by linarith) (by linarith) (by linarith) hw (by linarith)
  linarith

theorem column_value (z t : ℝ) (k : Fin a) :
    value z (column b t k) = (z + (((a:ℝ)-z)*b-a)*t)*b*t := by
  have hm : ∀ i, mass (column b t k i) = t := by intro i; simp [mass,column]
  have hd : ∀ i j, dot (column b t k i) (column b t k j) = t*t := by
    intro i j; simp [dot,column]
  have h : ∀ i, (∑ j : Fin b, if i = j then (0:ℝ) else
          (a:ℝ)*(t*t) - z*t*t) = ((b:ℝ)-1)*((a:ℝ)*(t*t) - z*t*t) := by
    intro i
    let f := (a:ℝ)*(t*t) - z*t*t
    have e : ∀ j, (if i = j then (0:ℝ) else f) = f - if i = j then f else 0 := by
      intro j; split_ifs <;> simp
    change (∑ j, if i = j then (0:ℝ) else f) = _ * f
    simp only [e,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sum_ite_eq,mem_univ,ite_true]
    ring
  simp only [value,within,between,cross,hm,hd,h,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem column_change (z t : ℝ) (k : Fin a) :
    change z t (column b t k) =
      (b:ℝ)*t^2*(((a:ℝ)-z)*((b:ℝ)-1)-2*((a:ℝ)-1)*((a:ℝ)-z)) := by
  have hm : ∀ i, mass (column b t k i) = t := by intro i; simp [mass,column]
  have hd : ∀ i, dot (column b t k i) (column b t k i) = t*t := by
    intro i; simp [dot,column]
  have hh : ∀ i, within z (rest t (column b t k i)) - within z (full a t) =
      -2*((a:ℝ)-1)*((a:ℝ)-z)*t^2 - (-z*t^2 + z*t) := by
    intro i
    have e := cut_formula (column b t k i) z t
    rw [show within z (column b t k i) = -z*t^2 + z*t by
      unfold within; rw [hm,hd]; ring] at e
    unfold varA at e
    rw [hm,hd] at e
    linarith
  simp only [change,column_value,hh,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem prism_exact_ratio (t : ℝ) (hb : (b:ℝ) = 2*a-1) :
    (∑ k : Fin a, value (a-1:ℝ) (column b t k)) =
    (t+1)*((b:ℝ)*within (a-1:ℝ) (full a t)) := by
  simp only [column_value,within,full,mass,dot,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,hb]
  ring

theorem rook_exact_ratio (z : ℝ) :
    ((a:ℝ)-1)*(∑ k : Fin a, value z (column b 1 k)) =
    ((b:ℝ)-1)*((b:ℝ)*within z (full a 1)) := by
  simp only [column_value,within,full,mass,dot,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

/-- Sum a per-block estimate over an arbitrary partition, even with
    fractional cell counts. -/
theorem partition_upper {L : Type} [Fintype L] (Y : L → Table b a) (t z K : ℝ)
    (covers : ∀ i j, ∑ l, Y l i j = t)
    (bound : ∀ l, value z (Y l) ≤ K*size (Y l)) :
    ∑ l, value z (Y l) ≤ K*((b:ℝ)*a*t) := by
  refine (sum_le_sum (s := univ) (fun l _ => bound l)).trans_eq ?_
  rw [← mul_sum]
  unfold size mass
  rw [sum_comm]
  have e : ∀ i, (∑ l, ∑ j, Y l i j) = (a:ℝ)*t := by
    intro i; rw [sum_comm]; simp [covers]
  simp only [e,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring
end Leiden.Grid
