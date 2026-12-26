module

public import LeidenQuality.Deterministic

@[expose] public section

/-! Connectivity after deleting vertices, and bounds for the exact
    standard-modularity optimum in the tall regime. -/
noncomputable section
open Finset
namespace Leiden.HubGrid
variable {a b : ℕ}

/-- Even after deleting fewer than a vertices, the remaining diameter is
at most three. Equal endpoints allow a step of length zero. -/
theorem robust (S : Finset (Pt a b)) (hs : S.card < a) (x y : Pt a b) :
    ∃ u v : Pt a b, u ∉ S ∧ v ∉ S ∧
    (x = u ∨ A x u = 1) ∧ (u = v ∨ A u v = 1) ∧ (v = y ∨ A v y = 1) := by
  have ex : ∃ j : Fin a, some j ∉ S.image col := by
    by_contra! he
    have sub : univ.image (some : Fin a → Option (Fin a)) ⊆ S.image col := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact he j
    have hle := (card_le_card sub).trans card_image_le
    rw [card_image_of_injective _ (Option.some_injective (Fin a)),card_univ,Fintype.card_fin] at hle
    exact (not_le.mpr hs) hle
  obtain ⟨j,hj⟩ := ex
  have clean : ∀ i : Fin b, (i,some j) ∉ S :=
    fun i h => hj (mem_image.mpr ⟨(i,some j),h,rfl⟩)
  refine ⟨(x.1,some j),(y.1,some j),clean _,clean _,?_,?_,?_⟩
  · by_cases h : x.2 = some j
    · exact .inl (Prod.ext rfl h)
    exact .inr (by simp [A,h])
  · by_cases h : x.1 = y.1
    · exact .inl (Prod.ext h rfl)
    exact .inr (by simp [A,h])
  · by_cases h : some j = y.2
    · exact .inl (Prod.ext rfl h)
    exact .inr (by simp [A,h])

/-- Normalization at standard resolution, even for fixed width. -/
theorem fixed_width (ha : 2 ≤ (a:ℝ)) (hb : 2 ≤ (b:ℝ)) :
    Q 1 (row (a:=a) (b:=b)) = (a:ℝ)*(b-1:ℝ)/((b:ℝ)*(a+b:ℝ)) ∧
    Q 1 (row (a:=a) (b:=b)) < (a:ℝ)*(a+1:ℝ)/Fintype.card (Pt a b) := by
  have pa : 0 < (a:ℝ) := by linarith
  have pb : 0 < (b:ℝ) := by linarith
  rw [row_quality ha hb]
  simp only [Pt,Fintype.card_prod,Fintype.card_fin,Fintype.card_option,Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  constructor
  · field_simp; ring
  field_simp
  nlinarith

end Leiden.HubGrid

namespace Leiden.Tall
variable {x y b p c a : ℝ}

/-- In one block a pair of ordinary columns contributes at most
this much beyond separate columns. -/
theorem pair (hx : 0 ≤ x) (hy : 0 ≤ y) (xu : x ≤ b) (yu : y ≤ b)
    (hp : 1 ≤ b*p) :
    2*b*(min x y - p*x*y) ≤ x*(b-x) + y*(b-y) := by
  have h := mul_le_mul_of_nonneg_right hp (mul_nonneg hx hy)
  rcases le_total x y with hxy|hxy
  · rw [min_eq_left hxy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ b-y+x by linarith)]
  rw [min_eq_right hxy]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ b-x+y by linarith)]

theorem attachment (hx : 0 ≤ x) (xu : x ≤ b) (hc : 0 ≤ c) (hc' : b*c ≤ 1) :
    min x y - c*x*y ≤ (1-b*c)*x + c*x*(b-x) := by
  rcases le_total x y with hxy|hxy
  · rw [min_eq_left hxy]
    nlinarith [mul_le_mul_of_nonneg_left hxy (mul_nonneg hc hx)]
  rw [min_eq_right hxy]
  have e : 0 ≤ 1-c*x := by nlinarith [mul_le_mul_of_nonneg_left xu hc]
  nlinarith [mul_le_mul_of_nonneg_right hxy e]

theorem split_loss (ha : 2 ≤ a) (ht : 8*a ≤ b) (hx : 1 ≤ x) (xu : x ≤ b-1)
    (hp : p ≤ 1/a + 1/b) (hc : c ≤ 1/b) :
    a < (1-p-(a-1)/b-2*c)*x*(b-x) := by
  have pa : 0 < a := by linarith
  have pb : 0 < b := by linarith
  have h1 : 1/a ≤ 1/2 := by rw [div_le_iff₀ pa]; linarith
  have h2 : (a-1)/b + 3*(1/b) ≤ 1/4 := by field_simp; linarith
  have h3 : 1/4 ≤ 1-p-(a-1)/b-2*c := by linarith
  have h4 : b-1 ≤ x*(b-x) := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr xu)]
  nlinarith only [mul_le_mul_of_nonneg_right h3 (show 0 ≤ x*(b-x) by linarith),h4,ha,ht]

/-- With b/a hubs per column this is the exact quality if a divides b.
The formula is a count identity, conditional on that allocation. -/
theorem balanced (ha : 0 < a) (hb : 0 < b) :
    (a*b*(b-1)+2*b)/(a*b*(a+b)) -
    a*((b*(a+b-1)+a*(b/a))/(a*b*(a+b)))^2 =
      (b-1+2/a)/(a+b)-1/a := by
  field_simp
  ring

end Leiden.Tall
