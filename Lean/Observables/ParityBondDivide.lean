import ParityBondCost
/-!
# Removing the clipped second moment from a signed quadratic comparison
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
open Retained Torus.WilsonLoop.Marked YMCS.SeriesGradient

theorem remove_factor {d f s g e B R D t : ℝ}
    (ht : 0 < t) (h : 2*d ≤ t) (loss : |1-f| * t ≤ d)
    (a : |s| ≤ B * (t * R)) (b : |e| ≤ B * D)
    (k : s = f*g + e) :
    |s-g| ≤ 2 * (d*R + D) * B := by
  have br : 0 ≤ B*R := nonneg_of_mul_nonneg_left
    (by rw [mul_right_comm, mul_assoc]; exact (abs_nonneg _).trans a) ht
  have j : |1-f| ≤ 1/2 := (mul_le_mul_iff_left₀ ht).mp (loss.trans (by linarith))
  have p : 1/2 ≤ f := by linarith [(abs_le.mp j).2]
  have u := mul_le_mul_of_nonneg_right p (abs_nonneg (s-g))
  have i : f * (s-g) = -(1-f)*s + e := by linear_combination k
  rw [← abs_of_pos (show 0 < f by linarith),← abs_mul,i] at u
  have o := u.trans (abs_add_le _ _)
  rw [abs_mul,abs_neg] at o
  have v : |1-f| * |s| ≤ d * (B*R) :=
    (mul_le_mul_of_nonneg_left a (abs_nonneg _)).trans (by
      rw [show |1-f| * (B * (t * R)) = |1-f| * t * (B*R) by ring]
      exact mul_le_mul_of_nonneg_right loss br)
  linarith [o.trans (add_le_add v b)]

#print axioms remove_factor
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
