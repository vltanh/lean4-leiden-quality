module

public import LeidenQuality.Base

@[expose] public section

/-! A clique of centres with private degree-one leaves. r denotes the
    number of attached leaves per centre, so s in the paper is r+1. -/
noncomputable section
namespace Leiden.Leaves
open Finset
variable {g : ℝ} {r : ℕ}

structure Threshold (g : ℝ) (r : ℕ) : Prop where
  hg : 0 < g
  one : g < 1
  hr : 1 ≤ r
  before : g*r < 1
  after : 1 ≤ g*((r:ℝ)+1)

def step (g : ℝ) (k : ℕ) := if 0 < 1-g*((k:ℝ)+1) then k+1 else k

/-- Number attached after k visits by leaves that start as singletons. -/
def filled (g : ℝ) : ℕ → ℕ
  | 0 => 0
  | k+1 => step g (filled g k)

theorem saturation (h : Threshold g r) (k : ℕ) : filled g k = min k r := by
  induction k with
  | zero => simp [filled]
  | succ k ih =>
    rw [filled,ih]
    by_cases hk : k < r
    · have h1 : (k:ℝ)+1 ≤ r := by exact_mod_cast hk
      have e : 0 < 1-g*((k:ℝ)+1) := by
        linarith [mul_le_mul_of_nonneg_left h1 h.hg.le,h.before]
      rw [min_eq_left hk.le,min_eq_left hk,step,ite_eq_left e]
    · rw [min_eq_right (by omega : r ≤ k),min_eq_right (by omega : r ≤ k+1),
        step, ite_eq_right (by linarith [h.after])]

/-- A centre sees at most one link into any external star or single leaf.
    Even the best such target cannot yield a strictly positive move. -/
theorem centre_stays (h : Threshold g r) {k : ℕ} (hk : r ≤ k)
    {links volume : ℝ} (hl : links ≤ 1) (hv : 1 ≤ volume) :
    links - g*volume - (filled g k:ℝ)*(1-g) ≤ 0 := by
  rw [saturation h,min_eq_right hk]
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast h.hr
  nlinarith [h.hg,h.one]

/-- Prefix invariant for a first-in first-out initial queue. Counts
    keep track of earlier private-leaf visits. For a centre we check all
    possible external targets simultaneously. -/
inductive Visit (b : ℕ) where
  | leaf (i : Fin b)
  | centre (i : Fin b)

variable {b : ℕ}
def safe (g : ℝ) (cnt : Fin b → ℕ) : List (Visit b) → Prop
  | [] => True
  | .leaf i :: xs => safe g (Function.update cnt i (cnt i + 1)) xs
  | .centre i :: xs =>
      (∀ l v : ℝ, l ≤ 1 → 1 ≤ v → l-g*v-(filled g (cnt i):ℝ)*(1-g) ≤ 0) ∧
      safe g cnt xs

def early (r : ℕ) (cnt : Fin b → ℕ) : List (Visit b) → Prop
  | [] => True
  | .leaf i :: xs => early r (Function.update cnt i (cnt i + 1)) xs
  | .centre i :: xs => r ≤ cnt i ∧ early r cnt xs

theorem queue (h : Threshold g r) (xs : List (Visit b)) (cnt : Fin b → ℕ)
    (he : early r cnt xs) : safe g cnt xs := by
  induction xs generalizing cnt with
  | nil => trivial
  | cons e xs ih =>
    cases e with
    | leaf i => exact ih _ he
    | centre i =>
      rw [early] at he
      exact ⟨fun _ _ hl hv => centre_stays h he.1 hl hv, ih _ he.2⟩

/-- All subsets containing the centre, including the whole star.
    k is the size of the moving subset. A singleton destination can be
    a free private leaf. Every other star has r+1 vertices. -/
theorem move_centre (h : Threshold g r) {k d links : ℝ}
    (hk : 1 ≤ k) (gap : k ≤ r ∨ k = (r:ℝ)+1)
    (hd : 1 ≤ d) (he : links ≤ 1) :
    links - g*k*d - ((r:ℝ)+1-k)*(1-g*k) ≤ 0 := by
  have h1 := mul_le_mul_of_nonneg_left hd (mul_nonneg h.hg.le (by linarith : 0 ≤ k))
  rcases gap with h2 | h2
  · have h3 : 0 ≤ 1-g*k := by nlinarith [h.before,h.hg]
    nlinarith
  · rw [h2] at h1 ⊢
    linarith [h.after]

theorem split_centre (h : Threshold g r) {k : ℝ}
    (gap : k ≤ r ∨ k = (r:ℝ)+1) :
    0 ≤ ((r:ℝ)+1-k)*(1-g*k) := by
  rcases gap with e | e
  · exact mul_nonneg (by linarith) (by nlinarith [h.before,h.hg])
  · simp [e]

theorem move_leaves (h : Threshold g r) {k d : ℝ} (hk : 1 ≤ k)
    (hd : 0 ≤ d) : -g*k*d - k*(1-g*((r:ℝ)+1-k)) ≤ 0 := by
  have h1 : 0 ≤ 1-g*((r:ℝ)+1-k) := by nlinarith [h.before,h.hg]
  have h0 : 0 ≤ k := by linarith
  exact sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h.hg.le) h0) hd).trans (mul_nonneg h0 h1))

theorem singleton (h : Threshold g r) : 1-g*((r:ℝ)+1) ≤ 0 := by linarith [h.after]

def star (g x : ℝ) := x - g*x*(x+1)/2
def clique (g x : ℝ) := (1-g)*x*(x-1)/2

theorem star_max (h : Threshold g r) (l : ℕ) : star g l ≤ star g r := by
  unfold star
  by_cases e : l ≤ r
  · by_cases he : l = r
    · subst l; exact le_rfl
    have hh : (l:ℝ)+1 ≤ r := by exact_mod_cast (show l+1 ≤ r by omega)
    have h1 : 0 ≤ 2-g*((r:ℝ)+l+1) := by nlinarith [h.before,h.hg]
    nlinarith [mul_nonneg (show 0 ≤ (r:ℝ)-l by linarith) h1]
  · have hh : (r:ℝ)+1 ≤ l := by exact_mod_cast (show r+1 ≤ l by omega)
    have h1 : 0 ≤ g*((r:ℝ)+l+1)-2 := by nlinarith [h.after,h.hg]
    nlinarith [mul_nonneg (show 0 ≤ (l:ℝ)-r by linarith) h1]

/-- A block contains k centres, l leaves and e incidences of leaves
    with their owner. The per-centre optimum is attained by the core. -/
theorem block_upper (h : Threshold g r) {B k e : ℝ} (l : ℕ)
    (hb : 2*star g r ≤ (1-g)*(B-r))
    (hk : k ≤ B) (hi : k = 0 ∨ (1 ≤ k ∧ (k ≤ r ∨ (r:ℝ)+1 ≤ k)))
    (he : e ≤ l) (hz : k = 0 → e = 0) :
    clique g k + e - g*k*l - g*(l:ℝ)*(l-1)/2 ≤ (1-g)*(B-1)*k/2 := by
  have hp : 0 ≤ (l:ℝ)*((l:ℝ)-1) := by
    by_cases h0 : l = 0
    · simp [h0]
    have h1 : 1 ≤ (l:ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
    nlinarith
  have h2 := mul_nonneg h.hg.le hp
  unfold clique
  rcases hi with h0 | ⟨h1,hk'|hk'⟩
  · rw [hz h0,h0]; linarith
  · have h3 := star_max h l
    have hp' : 0 ≤ star g r := by simpa [star] using star_max h 0
    have h4 := mul_nonneg (sub_nonneg.mpr h1) hp'
    have h5 := mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) h.hg.le) (Nat.cast_nonneg (α := ℝ) l)
    have h6 := mul_le_mul_of_nonneg_right
      (hb.trans (mul_le_mul_of_nonneg_left (show B-r ≤ B-k by linarith) (sub_nonneg.mpr h.one.le)))
      (by linarith : 0 ≤ k)
    unfold star at *
    linarith
  · have h3 : 1 ≤ g*k := by nlinarith [h.hg,h.after]
    have h4 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) l)
    have h5 := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.one.le) (sub_nonneg.mpr hk))
      (by linarith : 0 ≤ k)
    linarith

/-- Number of possible relative rank vectors, and of those forcing
    the bad answer. L+1 = r+d. Ranks are zero-based. -/
abbrev goodRanks (b r d : ℕ) := Fin b → {i : Fin (r+d) // r ≤ i.val}

def shiftEquiv (r d : ℕ) : Fin d ≃ {i : Fin (r+d) // r ≤ i.val} where
  toFun i := ⟨⟨r+i.val, by omega⟩, by simp⟩
  invFun j := ⟨j.val.val-r,by omega⟩
  left_inv i := by ext; simp
  right_inv j := by ext; simp; omega

theorem count_ranks (b r d : ℕ) :
    Fintype.card (goodRanks b r d) = d^b ∧
    Fintype.card (Fin b → Fin (r+d)) = (r+d)^b := by
  have hh := Fintype.card_congr (shiftEquiv r d)
  simp only [Fintype.card_fin] at hh
  simp [goodRanks,← hh]

theorem success (b : ℕ) {p : ℝ} (_h0 : 0 ≤ p) (h1 : p ≤ 1) :
    1-(b:ℝ)*p ≤ (1-p)^b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ,Nat.cast_succ]
    have hh := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr h1)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) b) (sq_nonneg p)]
end Leiden.Leaves
