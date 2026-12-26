module

public import LeidenQuality.Margin

@[expose] public section

/-! Cut definitions on arbitrary finite labelled graphs. We work with
ordered sums, allowing asymmetric W in the block identities. -/
noncomputable section
open Finset
namespace Leiden
variable {V L M : Type} [Fintype V] [DecidableEq L] [DecidableEq M]

def cut (W : V → V → ℝ) (S T : Finset V) := ∑ u ∈ S, ∑ v ∈ T, W u v

/-- Moving S into an empty label is unprofitable. -/
def Dense (p : V → L) (W : V → V → ℝ) :=
  ∀ i S, S ⊆ block p i → cut W S S ≤ cut W S (block p i)

/-- Moving all of one block into another is unprofitable. -/
def Separated (p : V → L) (W : V → V → ℝ) :=
  ∀ i j, i ≠ j → cut W (block p i) (block p j) ≤ 0

def SubsetOptimal (p : V → L) (W : V → V → ℝ) :=
  Dense p W ∧ ∀ i j, i ≠ j → ∀ S, S ⊆ block p i →
    cut W S (block p j) ≤ cut W S (block p i) - cut W S S

variable {p : V → L} {W : V → V → ℝ}

theorem SubsetOptimal.separated (hp : SubsetOptimal p W) : Separated p W := by
  intro i j hij
  simpa using hp.2 i j hij (block p i) (Subset.refl _)

lemma mem_own (p : V → L) (u : V) : u ∈ block p (p u) := by simp [block]
lemma own (p : V → L) (W : V → V → ℝ) (u : V) :
    ∑ v ∈ block p (p u), W u v = surplus p W u := by
  unfold block surplus keep
  rw [sum_filter]
  refine sum_congr rfl fun v _ => ?_
  simp only [eq_comm (a := p v) (b := p u)]

lemma inactive_singleton [DecidableEq V] {u : V} (h : active p u = 0) :
    block p (p u) = {u} := by
  have h1 : (block p (p u)).card ≤ 1 := by
    unfold active at h
    split_ifs at h
    · norm_num at h
    · omega
  ext v
  rw [mem_singleton]
  exact ⟨fun hv => card_le_one.mp h1 _ hv _ (mem_own p u),by rintro rfl; exact mem_own p _⟩

lemma inactive_pair [DecidableEq V] (hp : Separated p W) {u v : V}
    (hu : active p u = 0) (hv : active p v = 0) (h : u ≠ v) : W u v ≤ 0 := by
  have he : p u ≠ p v := by
    intro e
    have hh := mem_own p u
    rw [e,inactive_singleton hv,mem_singleton] at hh
    exact h hh
  have hh := hp (p u) (p v) he
  rw [inactive_singleton hu,inactive_singleton hv] at hh
  simpa [cut] using hh

lemma active_cases (p : V → L) (u : V) : active p u = 0 ∨ active p u = 1 := by
  unfold active; split <;> simp

lemma score_fibres [Fintype L] (p : V → L) (W : V → V → ℝ) :
    score p W = ∑ i, cut W (block p i) (block p i) := by
  change (∑ u, surplus p W u) = _
  rw [← sum_fiberwise univ p (surplus p W)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun u hu => ?_
  rw [← own, (mem_filter.mp hu).2]

theorem Dense.refine_le [Fintype L] [Fintype M] (hp : Dense p W) (q : V → M) :
    score (fun u => (p u,q u)) W ≤ score p W := by
  let r := fun u => (p u,q u)
  rw [score_fibres]
  change _ ≤ ∑ u, surplus p W u
  rw [← sum_fiberwise univ r (surplus p W)]
  refine sum_le_sum fun i _ => (hp i.1 (block r i) ?_).trans_eq ?_
  · intro u hu
    exact mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst (mem_filter.mp hu).2⟩
  · refine sum_congr rfl fun u hu => ?_
    have e : p u = i.1 := congrArg Prod.fst (mem_filter.mp hu).2
    rw [← own,e]

variable [DecidableEq V] {A : V → V → ℝ} {g μ ρ : ℝ}

theorem Dense.margin [Fintype L] (hp : Dense p (cpm A g)) (h : GapGraph A g μ ρ) :
    μ*(∑ u, active p u) ≤ 2*score p (cpm A g) := by
  apply margin_lower h
  · intro u
    have hh := hp (p u) {u} (singleton_subset_iff.mpr (mem_own p u))
    rw [cut,cut,sum_singleton,sum_singleton,sum_singleton,own] at hh
    simpa [cpm,h.diag] using hh
  · intro u v he hv
    have hn : u ≠ v := by intro e; subst v; simp [h.diag] at hv
    have hh := hp (p u) {u,v} (by
      intro x hx; simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl <;> simp [block,he])
    unfold cut at hh
    rw [sum_pair hn,sum_pair hn,sum_pair hn,sum_pair hn,own,he,own] at hh
    have h1 := ((h.edge u v).resolve_left hv.ne').1
    simp only [cpm,h.diag,ite_true,ite_eq_right hn, ite_eq_right (Ne.symm hn),h.sym v u] at hh
    linarith

end Leiden
