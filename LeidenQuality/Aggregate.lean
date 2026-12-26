module

public import LeidenQuality.Cuts

@[expose] public section

/-! Refinement may form any collection of pieces inside the old
communities. The quotient uses sums of the original signed weights. -/
noncomputable section
open Finset
namespace Leiden
variable {V J L : Type} [Fintype V] [Fintype J] [DecidableEq J] [DecidableEq L]

def liftSet (r : V → J) (S : Finset J) := univ.filter fun u => r u ∈ S

def quotientWeight (W : V → V → ℝ) (r : V → J) (i j : J) :=
  cut W (block r i) (block r j)

omit [Fintype J] in
lemma sum_lift (r : V → J) (S : Finset J) (f : V → ℝ) :
    ∑ i ∈ S, ∑ u ∈ block r i, f u = ∑ u ∈ liftSet r S, f u := by
  simp only [block,liftSet,sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq]

omit [Fintype J] in
lemma cut_lift (W : V → V → ℝ) (r : V → J) (S T : Finset J) :
    cut (quotientWeight W r) S T = cut W (liftSet r S) (liftSet r T) := by
  unfold quotientWeight cut
  have e : ∀ i, ∑ j ∈ T, ∑ u ∈ block r i, ∑ v ∈ block r j, W u v =
      ∑ u ∈ block r i, ∑ v ∈ liftSet r T, W u v := by
    intro i
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_lift r T (W u)
  simp only [e,sum_lift]

lemma lift_block (r : V → J) (a : J → L) (i : L) :
    liftSet r (block a i) = block (a ∘ r) i := by
  ext u; simp [block,liftSet]

theorem SubsetOptimal.aggregate {W : V → V → ℝ} {p : V → L}
    (hp : SubsetOptimal p W) (r : V → J) (a : J → L) (he : p = a ∘ r) :
    SubsetOptimal a (quotientWeight W r) := by
  subst p
  have sub : ∀ i S, S ⊆ block a i → liftSet r S ⊆ block (a ∘ r) i := by
    intro i S h u hu
    rw [← lift_block]
    exact mem_filter.mpr ⟨mem_univ _,h (mem_filter.mp hu).2⟩
  constructor
  · intro i S h
    rw [cut_lift,cut_lift,lift_block]
    exact hp.1 i _ (sub i S h)
  · intro i j hij S h
    rw [cut_lift,cut_lift,cut_lift,lift_block,lift_block]
    exact hp.2 i j hij _ (sub i S h)

end Leiden
