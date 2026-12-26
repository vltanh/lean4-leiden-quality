module

public import LeidenQuality.Deterministic

@[expose] public section

/-! End-to-end normalization, from adjacency matrices to the usual
volume formula. No regularity, integrality or fixed label count needed. -/
noncomputable section
open Finset
namespace Leiden.Resolution
variable {V L J : Type} [Fintype V] [DecidableEq L] [DecidableEq J]

def degree (A : V → V → ℝ) (x : V) := ∑ y, A x y
def matrix (A : V → V → ℝ) (ρ : ℝ) (x y : V) :=
  A x y - ρ / total A * degree A x * degree A y
def quality (A : V → V → ℝ) (ρ : ℝ) (p : V → L) :=
  score p (matrix A ρ) / total A

theorem normalization [Fintype L] (A : V → V → ℝ) (ρ : ℝ) (p : V → L) :
    quality A ρ p = ∑ i, (cut A (block p i) (block p i) / total A -
      ρ * ((∑ u ∈ block p i, degree A u) / total A)^2) := by
  rw [quality,score_fibres,div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [cut,matrix,sum_sub_distrib,← mul_sum,← sum_mul]
  simp only [div_eq_mul_inv]
  ring

theorem separated_bound [Fintype L] {A : V → V → ℝ} {ρ : ℝ} {p : V → L}
    (hm : 0 < total A) (sep : Separated p (matrix A ρ)) : 1-ρ ≤ quality A ρ p := by
  let B := matrix A ρ
  have e : total B = (1-ρ)*total A := by
    change (∑ u, ∑ v, (A u v - ρ / total A * degree A u * degree A v)) = _
    have ha : ∑ u, degree A u = total A := rfl
    simp only [sum_sub_distrib,← mul_sum,← sum_mul,ha]
    change total A - ρ / total A * total A * total A = _
    field_simp
  rw [quality,le_div_iff₀ hm,← e,score_fibres]
  rw [total,← sum_fiberwise univ p]
  refine sum_le_sum fun i _ => ?_
  change (∑ u ∈ block p i, ∑ v, B u v) ≤ _
  have decomp : (∑ u ∈ block p i, ∑ v, B u v) =
      ∑ j, cut B (block p i) (block p j) := by
    unfold cut
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun u _ => (sum_fiberwise univ p (B u)).symm
  rw [decomp,← sum_erase_add _ _ (mem_univ i)]
  exact add_le_of_nonpos_left (sum_nonpos fun j hj => sep i j (Ne.symm (mem_erase.mp hj).1))

theorem upper {A : V → V → ℝ} {ρ : ℝ} (hm : 0 < total A)
    (nonneg : ∀ x y, 0 ≤ A x y) (hr : 0 ≤ ρ) (q : V → J) : quality A ρ q ≤ 1 := by
  have hd : ∀ x, 0 ≤ degree A x := fun x => sum_nonneg fun y _ => nonneg x y
  rw [quality,div_le_iff₀ hm,one_mul]
  refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
  rw [keep]
  split
  · exact sub_le_self _ (mul_nonneg (mul_nonneg (div_nonneg hr hm.le) (hd x)) (hd y))
  exact nonneg x y

theorem guarantees [Fintype L] {A : V → V → ℝ} {ρ : ℝ} {p : V → L}
    (hm : 0 < total A) (nonneg : ∀ x y, 0 ≤ A x y) (hr : 0 ≤ ρ) (hr' : ρ ≤ 1)
    (sep : Separated p (matrix A ρ)) (q : V → J) :
    (1-ρ)*quality A ρ q ≤ quality A ρ p ∧ quality A ρ q - quality A ρ p ≤ ρ := by
  have hq := upper hm nonneg hr q
  have hp := separated_bound hm sep
  exact ⟨(mul_le_of_le_one_right (sub_nonneg.mpr hr') hq).trans hp,by linarith⟩

theorem hub_matrix (a b : ℕ) (ρ : ℝ) :
    matrix (HubGrid.A (a:=a) (b:=b)) ρ = HubGrid.W (ρ / HubGrid.M a b) := by
  funext x y
  simp only [matrix,degree,HubGrid.mass,HubGrid.degree,HubGrid.W]

theorem hub_quality {a b : ℕ} (ρ : ℝ) (p : HubGrid.Pt a b → L) :
    quality HubGrid.A ρ p = HubGrid.Q ρ p := by
  rw [quality,hub_matrix,HubGrid.mass,HubGrid.Q]

/-- An actual maximum over a single finite label type dominates all
partitions, including labelings with an arbitrary codomain. -/
theorem maximum [DecidableEq V] (A : V → V → ℝ) (ρ : ℝ) :
    ∃ q : V → V, ∀ (K : Type) [DecidableEq K] (p : V → K),
      quality A ρ p ≤ quality A ρ q := by
  obtain ⟨q,_,hq⟩ := exists_max_image univ (quality A ρ : (V → V) → ℝ) ⟨id,mem_univ _⟩
  refine ⟨q,?_⟩
  intro K _ p
  let pick := fun i : Set.range p => Classical.choose i.property
  let r := fun v => pick ⟨p v,v,rfl⟩
  have he : ∀ v, p (r v) = p v := fun v => Classical.choose_spec
    (show ∃ x, p x = p v from (⟨p v,v,rfl⟩ : Set.range p).property)
  have same : ∀ x y, p x = p y ↔ r x = r y := by
    intro x y
    refine ⟨fun h => congrArg pick (Subtype.ext h),fun h => ?_⟩
    exact (he x).symm.trans ((congrArg p h).trans (he y))
  rw [quality,Local.score_same _ same]
  exact hq r (mem_univ _)

open HubGrid

/-- The extremal result with a maximizing partition, the graph-derived
matrix, and the literal approximation ratio. Fix ρ = 1 for modularity. -/
theorem deterministic {ρ ε : ℝ} (hr : 1 ≤ ρ) (ep : 0 < ε) (N : ℕ) :
    ∃ (a : ℕ) (q : Pt a (a^2) → Pt a (a^2)), N < a ∧
      (∀ (K : Type) [DecidableEq K] (p : Pt a (a^2) → K),
        quality A ρ p ≤ quality A ρ q) ∧
      1 - ε < quality A ρ q ∧ quality A ρ q ≤ 1 ∧
      Local.Strict (matrix A ρ) (row (a:=a) (b:=a^2)) ∧
      (∀ us : List (Pt a (a^2)), (∃ z, Local.Run (matrix A ρ) id us z) ∧
        ((∀ u, u ∈ us) → ∀ z, Local.Run (matrix A ρ) id us z →
         (∀ x y, z x = z y ↔ row x = row y) ∧
         0 < quality A ρ z ∧ quality A ρ z / quality A ρ q < ε ∧
         1 - ε < quality A ρ q - quality A ρ z)) := by
  obtain ⟨a,ha,hw,st,lo,runs⟩ := arbitrarily_bad hr N ep
  obtain ⟨q,optimal⟩ := maximum (A (a:=a) (b:=a^2)) ρ
  have hc := optimal _ col
  rw [hub_quality,hub_quality] at hc
  refine ⟨a,q,ha,optimal,?_,?_,?_,?_⟩
  · rw [hub_quality]; exact lo.trans_le hc
  · rw [hub_quality]; exact HubGrid.upper hw.ha hw.hb (by linarith) q
  · rw [hub_matrix]; exact st
  intro us
  rw [hub_matrix]
  refine ⟨(runs us).1,?_⟩
  intro cover z run
  obtain ⟨same,pos,ratio,gap⟩ := (runs us).2 cover z run _ q hc
  have he := optimal _ z
  rw [hub_quality,hub_quality] at he
  rw [hub_quality,hub_quality]
  exact ⟨same,pos,(div_lt_iff₀ (pos.trans_le he)).mpr ratio,gap⟩

end Leiden.Resolution
