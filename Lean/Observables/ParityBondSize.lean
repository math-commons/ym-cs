import ParityBondRule
/-!
# Bounds for the real quadratic coefficients in a single passage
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
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open ScoreRows
open Torus.WilsonLoop.Marked.Ray
open YMCS.Degrees YMCS.MeanSeries
namespace Retained
variable {c t : ℝ} {f : Field N → ℂ} {F : Series (AngleSlot N)}
open YMCS.SeriesGradient
open Torus.WilsonLoop.Marked.Ball.Slot
variable {V : ℝ → Field N} {A : Fields N}

theorem jet_bound {x : Site N} {B : ℝ} (live : 0 < p.t)
    (g : GaugeFixed f) (a : Rated p x f B) (A : Fields N) :
    ‖jet f A‖ ≤ ‖direction p.t A‖^2 * B := by
  obtain ⟨b,F,h,d⟩ := a
  rw [jet_eq live p.room.live (chart_small p).le g d]
  exact (part_bound F _ 2).trans (mul_le_mul_of_nonneg_left
    ((SpatialCost.boundNorm _ _).trans ((select_bound _ (· = 2) _).trans h))
    (sq_nonneg _))

theorem PairRemainder.all_fields {s : PairStep 1} {F : Series (AngleSlot s.M)}
    (h : PairRemainder s F) (u : AngleSlot s.M → ℝ) :
    ‖evaluateReal F u‖ ≤ ‖u‖^2 * Resolution.retainedBudget s 2 := by
  have k := part_bound F u 2
  rw [h.1] at k
  exact k.trans (mul_le_mul_of_nonneg_left ((SpatialCost.boundNorm _ _).trans h.2)
    (sq_nonneg _))

#print axioms jet_bound
#print axioms PairRemainder.all_fields
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
