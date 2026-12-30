import WModeOdd
import WOffsetBill
/-! A uniform price for all pairs closer than the square of the box fraction. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {S m : ℕ} {δ A B : ℝ}

def length (S : ℕ) (δ : ℝ) := ⌊δ*S/4⌋₊ + 1

def tiny (S : ℕ) (δ : ℝ) (j : ℕ) :=
  if (j:ℝ) < δ^2*S then 2 * (zoom S j)^((1:ℝ)/2) else 0

lemma tiny_nonneg (S : ℕ) (δ : ℝ) (j : ℕ) : 0 ≤ tiny S δ j := by
  unfold tiny zoom
  split <;> positivity

lemma tiny_log (s : 0 < S) {j : ℕ} (w : (j:ℝ) < δ^2*S) :
    1 + Real.log (zoom S j) ≤ tiny S δ j := by
  have p : 0 < zoom S j := by unfold zoom;positivity
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos p ((1:ℝ)/2))
  rw [Real.log_rpow p] at h
  rw [tiny,if_pos w]
  linarith only [h]

lemma tiny_sum (s : 0 < S) (d : 0 < δ) (v : 1 ≤ δ^2*S) (m : ℕ) :
    ∑ j ∈ range m, tiny S δ j ≤ 8*δ*S := by
  let b := ⌊δ^2*S⌋₊ + 1
  have z : (0:ℝ) < S := by exact_mod_cast s
  have e : (b:ℝ) ≤ 2*δ^2*S := by
    unfold b
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.floor_le (show 0 ≤ δ^2*S by positivity),v]
  have w : ((b:ℝ) / S)^((1:ℝ)/2) ≤ 2*δ := by
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,(div_le_iff₀ z).mpr ?_⟩
    nlinarith only [e,show 0 ≤ δ^2*S by positivity]
  have u := strip_average (θ:=(1:ℝ)/2) (by norm_num) (by norm_num) s b
  rw [show 1-(1:ℝ)/2=1/2 by norm_num] at u
  have h := (div_le_iff₀ z).mp (u.trans (div_le_div_of_nonneg_right w (by norm_num)))
  calc
    _ = ∑ j ∈ (range m).filter (fun j : ℕ => (j:ℝ) < δ^2*S),
          2 * (zoom S j)^((1:ℝ)/2) := by rw [sum_filter];rfl
    _ ≤ ∑ j ∈ range b, 2 * (zoom S j)^((1:ℝ)/2) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by unfold zoom;positivity)
      intro j a
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp a).2.le))
    _ ≤ _ := by rw [← mul_sum];linarith only [h]

theorem tiny_row (s : 0 < S) (d : 0 < δ) (v : 1 ≤ δ^2*S) (x : Fin (length S δ)) :
    ∑ y, tiny S δ (delay x y) ≤ 64*(length S δ:ℝ) := by
  have e : δ*S/4 < (length S δ:ℝ) := by
    rw [length,Nat.cast_add,Nat.cast_one];exact Nat.lt_floor_add_one _
  refine (row_bound _ (tiny_nonneg S δ) x).trans ?_
  linarith only [tiny_sum s d v (length S δ),e]

#print axioms tiny_row
#print axioms tiny_log

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
