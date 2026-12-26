module

public import LeidenQuality.Base

@[expose] public section
noncomputable section
open Finset
namespace Leiden.Insertion
variable {I : Type} [Fintype I]

/-- Twice H(T) + cut(T,U) is the sum of singleton surpluses
    over the complement T, where U and T partition the old block. -/
theorem discrepancy {hu ht cut p g pairs : ℝ}
    (hs : 0 ≤ 2*ht+cut) (hc : 0 ≤ cut)
    (hd : g ≤ p) (hp : 0 ≤ pairs) :
    hu - (p-g)*pairs ≤ hu+ht+cut := by
  linarith [mul_nonneg (sub_nonneg.mpr hd) hp]

/-- Transfer a uniform bound on the negative meet contribution
    to the approximation ratio. -/
theorem transfer {P Q meet D : ℝ} (h : I → ℝ) (loss : I → ℝ)
    (hi : Q+meet ≤ 2*P) (hs : ∑ i, h i = P) (hm : -meet ≤ ∑ i, loss i)
    (hd : ∀ i, loss i ≤ D*h i) : Q ≤ (2+D)*P := by
  have hh := sum_le_sum (s := univ) (fun i _ => hd i)
  rw [← mul_sum,hs] at hh
  linarith

/-- Affine-plane direction graphs. On mean-zero vectors each
    direction acts as q times a line projection minus the identity.
    p counts selected projection energy and r the remaining energy. -/
theorem direction {q d p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hd : 1 ≤ d) (hd' : d ≤ q) :
    |(q-d)*p - d*r| ≤ q*(p+r) := by
  rw [abs_le]
  constructor <;> nlinarith

/-- After diagonalizing the two sides, the mean contribution in
    the contrast coordinates has diagonal a and off-diagonal b/2. -/
theorem contrast (x y z a b δ : ℝ) (hb : 0 ≤ b) (ha : a+b ≤ δ) :
    a*(x^2+y^2+z^2)+b*(x*y+x*z+y*z) ≤ δ*(x^2+y^2+z^2) := by
  have h1 : 0 ≤ x^2+y^2+z^2-x*y-x*z-y*z := by
    nlinarith [sq_nonneg (x-y),sq_nonneg (x-z),sq_nonneg (y-z)]
  linarith [mul_nonneg hb h1, mul_le_mul_of_nonneg_right ha
    (show 0 ≤ x^2+y^2+z^2 by positivity)]

theorem means (x y z b : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hb : b ≤ 0) :
    b*(x*y+x*z+y*z) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (by positivity)

/-- Combine the three orthogonal estimates for the insertion form.
    U,V,N are the squared norms of means, contrasts and cell residuals. -/
theorem certificate {u v n U V N δ q : ℝ}
    (hu : u ≤ δ*U) (hv : v ≤ δ*V) (hn : n ≤ 4*q*N)
    (hd : 4*q ≤ δ) (hN : 0 ≤ N) :
    u+v+n-δ*(U+V+N) ≤ 0 := by
  linarith [mul_le_mul_of_nonneg_right hd hN]

/-- A finite rounding certificate for the four cell degrees.
    t = q^2 and τ = 3σ/4. -/
theorem rounding {q t σ g d₀ d₁ e₀ e₁ : ℝ}
    (hq : 4 ≤ q) (hg : 0 < g) (hg1 : g < 1) (hσ : 48*q ≤ σ*t)
    (h0 : (g-σ)*t+3*(q-1) ≤ d₀) (h0' : d₀ ≤ (g-σ)*t+4*(q-1))
    (h1 : (g+σ)*t+3*(q-1) ≤ d₁) (h1' : d₁ ≤ (g+σ)*t+4*(q-1))
    (k0 : (g+3*σ/4)*t-(q-1) ≤ e₀) (k0' : e₀ ≤ (g+3*σ/4)*t)
    (k1 : (g-3*σ/4)*t-(q-1) ≤ e₁) (k1' : e₁ ≤ (g-3*σ/4)*t) :
    let δ := d₀+d₁-g*(2*t-1)
    4*q ≤ δ ∧ δ ≤ 8*q ∧ e₀+e₁-2*g*t ≤ 0 ∧ 0 ≤ e₀-e₁ ∧
    d₀-d₁+g+(e₀-e₁) ≤ δ ∧ σ*t/2 ≤ d₀+2*e₀-g*(3*t-1) := by
  dsimp
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> linarith

theorem affine_ratio {σ q δ K : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (h : δ ≤ 8*q) (hk : σ*q^2/2 ≤ K) : δ/K ≤ 16/(σ*q) := by
  have hK : 0 < K := lt_of_lt_of_le (by positivity) hk
  rw [div_le_div_iff₀ hK (by positivity)]
  linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ σ*q by positivity)]
end Leiden.Insertion
