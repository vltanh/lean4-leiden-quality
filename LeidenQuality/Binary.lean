module

public import LeidenQuality.Sparsity

@[expose] public section

/-! Sharp mass of nonsingleton blocks for the unweighted Constant Potts Model. -/
noncomputable section
open Finset
namespace Leiden

variable {V L M : Type} {A : V → V → ℝ} {g : ℝ}
  [Fintype V] [DecidableEq V] [DecidableEq L] {p : V → L}

/-- Every proper nonempty subset of a dense block has an edge to its complement. -/
lemma Dense.crossing (hp : Dense p (cpm A g)) (hg : 0 < g)
    (i : L) (S : Finset V) (sub : S ⊆ block p i) (ne : S.Nonempty)
    (proper : S ≠ block p i) :
    ∃ u ∈ S, ∃ v ∈ block p i \ S, 0 < A u v := by
  have hs : (block p i \ S).Nonempty :=
    sdiff_nonempty.mpr fun h => proper (Subset.antisymm sub h)
  have hh := sub_nonneg.mpr (hp i S sub)
  rw [cut, cut, ← sum_sub_distrib] at hh
  by_contra hn
  apply hh.not_gt
  refine sum_neg (fun u hu => ?_) ne
  rw [← sum_sdiff_eq_sub sub]
  refine sum_neg (fun v hv => ?_) hs
  have hne : u ≠ v := fun h => (mem_sdiff.mp hv).2 (h ▸ hu)
  have h0 : A u v ≤ 0 := le_of_not_gt fun h => hn ⟨u,hu,v,hv,h⟩
  rw [cpm, ite_eq_right hne]
  exact sub_neg.mpr (h0.trans_lt hg)

/-- Grow a set with at least one edge per added vertex to the whole block. -/
lemma Dense.block_edges (hp : Dense p (cpm A g))
    (graph : GapGraph A g (1-g) (1-g)) (i : L) (ne : (block p i).Nonempty) :
    2*((block p i).card-1:ℝ) ≤ cut A (block p i) (block p i) := by
  let family := (block p i).powerset.filter (fun S => S.Nonempty ∧
      2*((S.card:ℝ)-1) ≤ cut A S S)
  have ex : family.Nonempty := by
    obtain ⟨u,hu⟩ := ne
    refine ⟨{u}, mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr hu), ?_⟩⟩
    simp [cut, graph.diag]
  obtain ⟨S,hs,hm⟩ := exists_max_image family card ex
  obtain ⟨hs',ns,bound⟩ := mem_filter.mp hs
  have sub := mem_powerset.mp hs'
  by_cases h : S = block p i
  · exact h ▸ bound
  obtain ⟨u,hu,v,hv,edge⟩ := hp.crossing graph.pos i S sub ns h
  obtain ⟨hv',hv''⟩ := mem_sdiff.mp hv
  have lower : 1 ≤ A u v := by linarith [((graph.edge u v).resolve_left edge.ne').1]
  have h1 : 1 ≤ ∑ x ∈ S, A x v :=
    lower.trans (single_le_sum (fun x _ => graph.nonneg x v) hu)
  have h2 : 1 ≤ ∑ x ∈ S, A v x :=
    (lower.trans_eq (graph.sym u v)).trans (single_le_sum (fun x _ => graph.nonneg v x) hu)
  have bigger : insert v S ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hv' sub), insert_nonempty _ _, ?_⟩
    rw [card_insert_of_notMem hv'', Nat.cast_add, Nat.cast_one]
    unfold cut at *
    simp only [sum_insert hv'', sum_add_distrib, graph.diag]
    linarith
  have := hm _ bigger
  rw [card_insert_of_notMem hv''] at this
  omega

/-- For integral block sizes at least two, the polynomial
`(k - 2) * (k - 3)` is nonnegative. -/
lemma small_penalty {k : ℕ} (hk : 2 ≤ k) (hd : g*((k:ℝ)-1) ≤ 1) :
    2*(1-g)*k ≤ 3*(2*((k:ℝ)-1) - g*k*((k:ℝ)-1)) := by
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have h1 : 0 ≤ ((k:ℝ)-2)*((k:ℝ)-3) := by
    rcases hk.eq_or_lt with rfl|h
    · norm_num
    have h3 : 3 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    exact mul_nonneg (by linarith) (by linarith)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)-1 by linarith)
  have h2 := mul_nonneg (show 0 ≤ (k:ℝ)*(3*(k:ℝ)-5) from
      mul_nonneg (Nat.cast_nonneg _) (by linarith)) (sub_nonneg.mpr hd)
  linarith

variable [Fintype L]

/-- In unordered units each nonsingleton block earns at least
`(1-g)/3` per vertex. A path on three vertices attains equality at `g=1/2`. -/
theorem binary_mass (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) :
    2*(1-g)*supportSize p ≤ 3*score p (cpm A g) := by
  exact weighted_mass (binary_gap g hg hg1 bin sym diag) hp

variable [Fintype M] [DecidableEq M]

/-- The cost of recovering positive pairs across blocks depends on the
support size and the number of vertices. -/
theorem binary_ratio (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → M) :
    score q (cpm A g) ≤ (1+3*g*(2*(Fintype.card V:ℝ)-supportSize p-2)/2)*score p (cpm A g) := by
  have hh := weighted_ratio (binary_gap g hg hg1 bin sym diag) hp hs q
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hg1)
  linarith

theorem binary_degree (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → M) {D : ℝ} (hD : 0 ≤ D) (cap : ∀ u, (∑ v, A u v) ≤ D) :
    score q (cpm A g) ≤ 3*D*score p (cpm A g) := by
  have graph := binary_gap g hg hg1 bin sym diag
  have cost : ∀ u v, posWeight (cpm A g) u v ≤ (1-g)*A u v := by
    intro u v
    by_cases e : u = v
    · subst v; simp [posWeight,cpm,diag]
    apply max_le (mul_nonneg graph.gap.le (graph.nonneg _ _))
    rw [cpm,ite_eq_right e]
    rcases bin u v with h|h <;> rw [h] <;> linarith
  have bound : ∀ u, (∑ v, posWeight (cpm A g) u v) ≤ (1-g)*D := by
    intro u
    have h := sum_le_sum (s := univ) fun v _ => cost u v
    rw [← mul_sum] at h
    exact h.trans (mul_le_mul_of_nonneg_left (cap u) graph.gap.le)
  have h := degree_ratio graph hp hs q (mul_nonneg graph.gap.le hD) bound
  apply le_of_mul_le_mul_left _ graph.gap
  linarith

theorem binary_sparse (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → M) {D : ℝ} (hD : 0 ≤ D) (cap : ∀ S, cut A S S ≤ D*S.card) :
    score q (cpm A g) ≤ 3*(D/g)*score p (cpm A g) := by
  have graph := binary_gap g hg hg1 bin sym diag
  have h := sparse_ratio graph hp hs q hD cap
  rw [mul_div_assoc] at h
  apply le_of_mul_le_mul_left _ graph.gap
  linarith

theorem binary_size (hg : 0 < g) (hg1 : g < 1)
    (bin : ∀ u v, A u v = 0 ∨ A u v = 1) (sym : ∀ u v, A u v = A v u)
    (diag : ∀ u, A u u = 0) (hp : Dense p (cpm A g)) (hs : Separated p (cpm A g))
    (q : V → M) :
    score q (cpm A g) ≤ (1+3*g*(Fintype.card V:ℝ))*score p (cpm A g) := by
  have hn : 0 ≤ supportSize p := sum_nonneg fun u _ => by
    rcases active_cases p u with e|e <;> simp [e]
  have mass := binary_mass hg hg1 bin sym diag hp
  have hp0 : 0 ≤ score p (cpm A g) := by
    linarith [mul_nonneg (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sub_nonneg.mpr hg1.le)) hn]
  exact (binary_ratio hg hg1 bin sym diag hp hs q).trans
    (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hg.le hn]) hp0)

/-- A path with all vertices in a single block attains the mass bound. -/
theorem binary_sharp :
    ∃ (A : Fin 3 → Fin 3 → ℝ) (p : Fin 3 → Unit),
      (∀ u v, A u v = 0 ∨ A u v = 1) ∧ (∀ u v, A u v = A v u) ∧
      (∀ u, A u u = 0) ∧ SubsetOptimal p (cpm A (1/2)) ∧
      supportSize p = 3 ∧ score p (cpm A (1/2)) = 1 := by
  let A := fun u v : Fin 3 => if u = v then (0:ℝ) else if u = 0 ∨ v = 0 then 1 else 0
  let p := fun _ : Fin 3 => ()
  have vertices : (univ : Finset (Fin 3)) = {0,1,2} := by decide
  have block_eq : block p () = univ := by simp [block,p]
  refine ⟨A,p,?_,?_,?_,⟨?_,?_⟩,?_,?_⟩
  · intro u v; unfold A; split_ifs <;> simp
  · intro u v; simp [A,eq_comm (a:=u) (b:=v),or_comm]
  · intro u; simp [A]
  · rintro ⟨⟩ S _
    rw [block_eq,cut,cut]
    simp only [← Fintype.sum_ite_mem S,vertices]
    by_cases a : (0:Fin 3) ∈ S <;> by_cases b : (1:Fin 3) ∈ S <;>
      by_cases c : (2:Fin 3) ∈ S <;> norm_num [A,cpm,a,b,c]
  · intro i j h; exact (h (Subsingleton.elim _ _)).elim
  · simp [supportSize,active,block,p]
  · norm_num [score,total,keep,vertices,A,p,cpm]

end Leiden
