module

public import LeidenQuality.Moves
public import LeidenQuality.Realization

@[expose] public section
noncomputable section
open Finset
namespace Leiden.Modularity

/-- Each ordered pair of cells gives a lower bound on how many
    matching edges cross. The quantity below is twice the signed
    cut of the selected vertices within one row. -/
def signedCut {k : ℕ} (s : Fin k → ℝ) (E : Fin k → Fin k → ℝ) (p t : ℝ) :=
  2*(1-p)*(∑ i, s i*(t-s i)) -
    ∑ i, ∑ j, if i = j then 0 else
      p*(s i*(t-s j)+s j*(t-s i))-E i j

theorem all_cuts {k : ℕ} (s : Fin k → ℝ) (E : Fin k → Fin k → ℝ) {p t : ℝ}
    (ht : 0 < t) (hk : (k:ℝ) ≤ t)
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, s i ≤ t)
    (hp : p*t ≤ 1) (he : ∀ i j, i ≠ j → |s i-s j| ≤ E i j) :
    0 ≤ signedCut s E p t := by
  let f := fun i => s i*(t-s i)
  let D := ∑ i, f i
  let L := ∑ i, ∑ j, if i = j then 0 else p*(s i*(t-s j)+s j*(t-s i))-E i j
  have h : t*L ≤ ∑ i, ∑ j, if i = j then 0 else f i + f j := by
    unfold L
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs with h
    · simp
    · exact matching ht (hs i) (hs' i) (hs j) (hs' j) hp (he i j h)
  rw [Grid.off_sum] at h
  have hD : 0 ≤ D := sum_nonneg fun i _ => mul_nonneg (hs i) (sub_nonneg.mpr (hs' i))
  have hh := row_cut (L := L/2) ht hk hp hD (by unfold D; linarith)
  change 0 ≤ 2*(1-p)*D-L
  linarith

def degree (k t : ℝ) := t-1 + k*(k-1)
def penalty (ρ k t : ℝ) := ρ*degree k t/(k^2*t)
def rowScore (ρ k t : ℝ) := 1-(k-1)^2/degree k t-ρ/k
def colScore (ρ k t : ℝ) := 1-(k-1)/degree k t-ρ/k

theorem parameters (ρ : ℝ) (hr : 0 < ρ) (hr1 : ρ < 1) (k : ℕ)
    (hk : 2 ≤ (k:ℝ)) (hbig : ρ ≤ ((k:ℝ)-1)*(1-ρ)) :
    ∃ t : ℕ, (k:ℝ) ≤ t ∧ 0 < degree k t ∧
      (k:ℝ)-1 < penalty ρ k t*k*t ∧ penalty ρ k t*t < 1 ∧
      1-ρ ≤ rowScore ρ k t ∧ rowScore ρ k t ≤ 1-ρ+2/degree k t ∧
      1-2*ρ/k ≤ colScore ρ k t := by
  let x := (k:ℝ)*(k-1:ℝ)*(1-ρ)/ρ
  have hk' : 0 < (k:ℝ) := by linarith
  have hx : (k:ℝ) ≤ x := by
    unfold x
    rw [le_div_iff₀ hr]
    linarith [mul_le_mul_of_nonneg_left hbig hk'.le]
  let t := ⌈x⌉₊ + 2
  have ht : (t:ℝ) = (⌈x⌉₊:ℝ)+2 := by simp [t]
  have htk : (k:ℝ) ≤ t := by linarith [Nat.le_ceil x]
  have ht' : 0 < (t:ℝ) := by linarith
  have hd : 0 < degree k t := by unfold degree; nlinarith
  have hl : (k:ℝ)*(k-1:ℝ) < ρ*degree k t := by
    have h' := (div_le_iff₀ hr).mp (Nat.le_ceil x)
    unfold degree
    linarith [congrArg (fun y : ℝ => y*ρ) ht]
  have hu : ρ*degree k t ≤ (k:ℝ)*(k-1:ℝ)+2*ρ := by
    have h' := Nat.ceil_lt_add_one (show 0 ≤ x by linarith)
    have h'' := (lt_div_iff₀ hr).mp (show (⌈x⌉₊:ℝ)-1 < x by linarith)
    unfold degree
    linarith [congrArg (fun y : ℝ => y*ρ) ht]
  have hw := window hk hr hr1 hl hu
  have he : penalty ρ k t*t = ρ*degree k t/(k:ℝ)^2 := by
    unfold penalty; field_simp
  refine ⟨t,htk,hd,?_,?_,sandwich hk hd hr hr1 hl hu⟩
  · rw [mul_right_comm,he]; exact hw.1
  · rw [he]; exact hw.2

/-- Arbitrarily large integral witnesses to the sharp modularity bound.
    The two scores sandwich every optimum via the column competitor. -/
theorem sharp (ρ ε : ℝ) (hr : 0 < ρ) (hr1 : ρ < 1) (he : 0 < ε) (N : ℕ) :
    ∃ k t : ℕ, N < k ∧ 2 ≤ (k:ℝ) ∧ (k:ℝ) ≤ t ∧
      (k:ℝ)-1 < penalty ρ k t*k*t ∧ penalty ρ k t*t < 1 ∧
      1-ρ ≤ rowScore ρ k t ∧ 0 < colScore ρ k t ∧
      rowScore ρ k t / colScore ρ k t < 1-ρ+ε := by
  obtain ⟨k,h⟩ := exists_nat_gt
    (max (N:ℝ) (max 4 (max (1+ρ/(1-ρ)) (8/ε))))
  simp only [max_lt_iff] at h
  obtain ⟨hN,hk,hb,hε⟩ := h
  have hk' : 0 < (k:ℝ) := by linarith
  have hbig := (div_lt_iff₀ (show 0 < 1-ρ by linarith)).mp
    (show ρ/(1-ρ) < (k:ℝ)-1 by linarith)
  obtain ⟨t,ht,hd,hl,hu,hR,hR',hC⟩ :=
    parameters ρ hr hr1 k (by linarith) hbig.le
  have h1 : 1/2 < colScore ρ k t := by
    have h2 : 2*ρ/k < 1/2 := (div_lt_iff₀ hk').mpr (by linarith)
    linarith
  have h2 : 2/degree k t ≤ 2/(k:ℝ) := by
    rw [div_le_div_iff₀ hd hk']
    unfold degree; nlinarith
  have h3 : 4/(k:ℝ) < ε/2 := by
    rw [div_lt_iff₀ hk']
    linarith [(div_lt_iff₀ he).mp hε]
  have h4 : 1-2/(k:ℝ) ≤ colScore ρ k t := by
    linarith [div_le_div_of_nonneg_right (show 2*ρ ≤ 2 by linarith) hk'.le]
  refine ⟨k,t,by exact_mod_cast hN,by linarith,ht,hl,hu,hR,by linarith,?_⟩
  rw [div_lt_iff₀ (by linarith : 0 < colScore ρ k t)]
  have ee : 4/(k:ℝ) = 2/(k:ℝ) + 2/(k:ℝ) := by ring
  linarith [mul_le_mul_of_nonneg_left h4 (show 0 ≤ 1-ρ by linarith),
    mul_pos hr (by positivity : 0 < 2/(k:ℝ)),mul_lt_mul_of_pos_left h1 he]
end Leiden.Modularity
