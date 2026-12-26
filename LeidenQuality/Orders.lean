module

public import LeidenQuality.Leaves
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Exact probability on permutations of all named vertices, proved by
    summing over every possible choice of one centre per family. -/
noncomputable section
open Finset
namespace Leiden.Leaves
abbrev Order (b m : ℕ) := (Fin b × Fin m) ≃ Fin (b*m)
variable {b m r d : ℕ}
def earlier (π : Order b m) (i : Fin b) (x : Fin m) :=
    univ.filter fun j => π (i,j) < π (i,x)

def rank (π : Order b m) (i : Fin b) (x : Fin m) : Fin m :=
  ⟨(earlier π i x).card, by
    have h : x ∉ earlier π i x := by simp [earlier]
    simpa using card_lt_univ_of_notMem h⟩

lemma rank_lt (π : Order b m) (i : Fin b) {x y : Fin m} (h : π (i,x) < π (i,y)) :
    rank π i x < rank π i y := by
  have hs : earlier π i x ⊆ earlier π i y := by
    intro z hz; exact mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hz).2 h⟩
  exact card_lt_card ((ssubset_iff_of_subset hs).mpr
    ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [earlier]⟩)

def ranks (π : Order b m) (i : Fin b) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (rank π i) (Finite.injective_iff_bijective.mp (by
    intro x y h
    rcases lt_trichotomy (π (i,x)) (π (i,y)) with e | e | e
    · exact False.elim ((rank_lt π i e).ne h)
    · exact (Prod.mk.inj (π.injective e)).2
    · exact False.elim ((rank_lt π i e).ne h.symm)))

def favorable (r : ℕ) (π : Order b m) (c : Fin b → Fin m) : ℕ :=
    if ∀ i, r ≤ (rank π i (c i)).val then 1 else 0

def relabel (c k : Fin b → Fin m) : Equiv.Perm (Fin b × Fin m) where
  toFun x := (x.1,Equiv.swap (c x.1) (k x.1) x.2)
  invFun x := (x.1,Equiv.swap (c x.1) (k x.1) x.2)
  left_inv x := by simp
  right_inv x := by simp

def shuffle (c k : Fin b → Fin m) : Equiv.Perm (Order b m) where
  toFun π := (relabel c k).trans π
  invFun π := (relabel c k).symm.trans π
  left_inv π := by ext x; simp
  right_inv π := by ext x; simp

theorem change_owner (π : Order b m) (c k : Fin b → Fin m) (i : Fin b) :
    rank (shuffle c k π) i (c i) = rank π i (k i) := by
  apply Fin.ext
  change (earlier _ _ _).card = (earlier _ _ _).card
  unfold earlier
  rw [card_filter,card_filter]
  let f := fun j : Fin m => if π (i,j) < π (i,k i) then (1:ℕ) else 0
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap (c i) (k i)) f)
  refine sum_congr rfl fun j _ => ?_
  simp [shuffle,relabel,f]

lemma same_count (r : ℕ) (c k : Fin b → Fin m) :
    (∑ π, favorable r π k) = ∑ π, favorable r π c := by
  refine Eq.trans ?_ (Equiv.sum_comp (shuffle c k) (fun π => favorable r π c))
  refine sum_congr rfl fun π _ => ?_
  simp only [favorable,change_owner]

def tailEq (b r d : ℕ) :
    {v : Fin b → Fin (r+d) // ∀ i, r ≤ (v i).val} ≃ goodRanks b r d where
  toFun x i := ⟨x.val i,x.property i⟩
  invFun y := ⟨fun i => (y i).val,fun i => (y i).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma choices (π : Order b (r+d)) :
    ∑ c, favorable r π c = d^b := by
  let F := fun v : Fin b → Fin (r+d) => if ∀ i, r ≤ (v i).val then (1:ℕ) else 0
  have e := (Equiv.piCongrRight (ranks π)).sum_comp F
  change (∑ c, F ((Equiv.piCongrRight (ranks π)) c)) = _
  rw [e]
  have hh := Fintype.card_congr (tailEq b r d)
  rw [Fintype.card_subtype, card_filter,(count_ranks b r d).1] at hh
  exact hh

/-- Exact probability as a cross-multiplied count. No independence
    assumption is needed. m = r+d is the number of family members. -/
theorem order_count (c : Fin b → Fin (r+d)) :
    (r+d)^b * (∑ π, favorable r π c) = Fintype.card (Order b (r+d)) * d^b := by
  have e : ∀ k : Fin b → Fin (r+d), (∑ π, favorable r π k) = ∑ π, favorable r π c :=
    fun k => same_count r c k
  have hh := sum_congr (s₁ := univ) rfl (fun k _ => e k)
  rw [sum_comm] at hh
  simp only [choices,sum_const,card_univ,smul_eq_mul,(count_ranks b r d).2] at hh
  exact hh.symm

theorem safe_centres {g : ℝ} (h : Threshold g r) (π : Order b m) (c : Fin b → Fin m)
    (hf : favorable r π c = 1) (i : Fin b) :
    filled g (earlier π i (c i)).card = r ∧
    ∀ l v : ℝ, l ≤ 1 → 1 ≤ v →
      l-g*v-(filled g (earlier π i (c i)).card:ℝ)*(1-g) ≤ 0 := by
  have hr : r ≤ (earlier π i (c i)).card := by
    unfold favorable at hf
    split_ifs at hf with he
    · exact he i
  exact ⟨(saturation h _).trans (min_eq_right hr),fun _ _ hl hv => centre_stays h hr hl hv⟩
end Leiden.Leaves
