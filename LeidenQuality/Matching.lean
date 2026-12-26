module

public import LeidenQuality.Cuts

@[expose] public section
/-! Certificates for a matching and singleton vertices on an arbitrary graph. -/
noncomputable section
open Finset
namespace Leiden
variable {V L : Type} [DecidableEq V]

lemma pair_cases {x y : V} {S : Finset V} (hs : S ⊆ {x,y}) :
    S = ∅ ∨ S = {x} ∨ S = {y} ∨ S = {x,y} := by
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · exact Or.inr (Or.inr (Or.inr (Subset.antisymm hs
        (insert_subset hx (singleton_subset_iff.mpr hy)))))
    · right; left
      ext u
      simp only [mem_singleton]
      constructor
      · intro hu
        rcases mem_insert.mp (hs hu) with e|e
        · exact e
        · rw [mem_singleton] at e; subst u; contradiction
      · rintro rfl; exact hx
  · have h : S ⊆ {y} := by
      intro u hu
      exact (mem_insert.mp (hs hu)).resolve_left (fun e => by subst u; contradiction)
    rcases subset_singleton_iff.mp h with e|e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Or.inl e))

variable [Fintype V] [DecidableEq L] {p : V → L} {W : V → V → ℝ}

/-- All nonempty blocks are singletons or pairs, with every pair
    receiving nonpositive signed weight from each outside vertex. -/
def Matched (p : V → L) (W : V → V → ℝ) (c : ℝ) :=
  (∀ i, block p i = ∅ ∨ (∃ x, block p i = {x}) ∨
    (∃ x y, x ≠ y ∧ block p i = {x,y} ∧ W x y = c ∧
      ∀ z, p z ≠ i → W z x + W z y ≤ 0)) ∧
  (∀ i j x y, i ≠ j → block p i = {x} → block p j = {y} → W x y ≤ 0)

omit [DecidableEq V] in
lemma in_label {i : L} {v : V} (h : v ∈ block p i) : p v = i := (mem_filter.mp h).2

theorem Matched.optimal {c : ℝ} (hp : Matched p W c) (hc : 0 ≤ c)
    (diag : ∀ x, W x x = 0) (sym : ∀ x y, W x y = W y x)
    (cap : ∀ x y, W x y ≤ c) : SubsetOptimal p W := by
  have split : Dense p W := by
    intro i S hs
    rcases hp.1 i with e|⟨x,e⟩|⟨x,y,hxy,e,hc',_⟩
    · rw [e] at hs ⊢; simp [subset_empty.mp hs]
    · rw [e] at hs ⊢
      rcases subset_singleton_iff.mp hs with rfl|rfl <;> simp [cut]
    · rw [e] at hs ⊢
      have he : W y x = c := (sym y x).trans hc'
      rcases pair_cases hs with rfl|rfl|rfl|rfl <;>
        simp [cut,sum_pair hxy,hc',he,hc]
  refine ⟨split,?_⟩
  intro i j hij S hs
  have hn := sub_nonneg.mpr (split i S hs)
  rcases hp.1 j with e|⟨z,ez⟩|⟨x,y,hxy,e,_,he⟩
  · rw [e]; simpa [cut] using hn
  · rw [ez]
    rcases hp.1 i with e|⟨x,e⟩|⟨x,y,hxy,e,hc',he⟩
    · rw [e] at hs; simp [cut,subset_empty.mp hs]
    · rw [e] at hs ⊢
      rcases subset_singleton_iff.mp hs with rfl|rfl
      · simp [cut]
      · simpa [cut] using hp.2 i j x z hij e ez
    · have hz : p z = j := in_label (by rw [ez]; simp : z ∈ block p j)
      have hh := he z (by rw [hz]; exact Ne.symm hij)
      have hcy : W y x = c := (sym y x).trans hc'
      rw [e] at hs ⊢
      rcases pair_cases hs with rfl|rfl|rfl|rfl
      · simp [cut]
      · simpa [cut,sum_pair hxy,diag,hc'] using cap x z
      · simpa [cut,sum_pair hxy,diag,hcy] using cap y z
      · simpa [cut,sum_pair hxy,sym x z,sym y z] using hh
  · apply le_trans _ hn
    rw [e]
    refine sum_nonpos fun z hz => ?_
    rw [sum_pair hxy]
    exact he z ((in_label (hs hz)).trans_ne hij)

/-- For a simple graph at g ≥ 1/2 this is the familiar maximal
    matching condition plus absence of triangles on matched edges. -/
theorem uncovered_matching {A : V → V → ℝ} {g : ℝ} (hg : 1/2 ≤ g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0)
    (blocks : ∀ i, block p i = ∅ ∨ (∃ x, block p i = {x}) ∨
      (∃ x y, x ≠ y ∧ block p i = {x,y} ∧ A x y = 1 ∧
        ∀ z, p z ≠ i → A z x + A z y ≤ 1))
    (free : ∀ i j x y, i ≠ j → block p i = {x} → block p j = {y} → A x y = 0) :
    SubsetOptimal p (cpm A g) := by
  have h : Matched p (cpm A g) (1-g) := by
    constructor
    · intro i
      rcases blocks i with e|e|⟨x,y,hxy,e,ha,hh⟩
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      right; right
      refine ⟨x,y,hxy,e,by simp [cpm,hxy,ha],?_⟩
      intro z hz
      have hx : z ≠ x := by
        rintro rfl; exact hz (in_label (by rw [e]; simp))
      have hy : z ≠ y := by
        rintro rfl; exact hz (in_label (by rw [e]; simp))
      simp only [cpm,ite_eq_right hx,ite_eq_right hy]
      linarith [hh z hz]
    · intro i j x y hij hx hy
      rw [cpm,free i j x y hij hx hy]
      split_ifs <;> linarith
  apply h.optimal (by linarith) (fun x => by simp [cpm,diag])
  · intro u v
    by_cases e : u = v
    · rw [e]
    · simp only [cpm,ite_eq_right e,ite_eq_right (Ne.symm e),sym u v]
  · intro u v
    by_cases e : u = v
    · subst v; simp [cpm,diag,hg1.le]
    · rw [cpm,ite_eq_right e]
      rcases bin u v with he|he <;> linarith

end Leiden
