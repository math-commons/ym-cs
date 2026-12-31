import LoopMarkedHueLinkAct
import ParityDualProbe
/-!
# A colour half-turn reverses any one retained coordinate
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

def axisLine (i : AngleSlot N) (j : AngleSlot N) := if i = j then (1:ℝ) else 0

theorem axis_unit (i j : AngleSlot N) : |axisLine i j| ≤ 1 := by
  unfold axisLine
  split <;> simp

theorem axis_flip (i : AngleSlot N) :
    ∃ g : SU, Hue.spinRow g (axisLine i) = -axisLine i := by
  obtain ⟨b,hb⟩ := exists_ne i.2
  refine ⟨halfturn b,?_⟩
  have eq (e) : Hue.channels (axisLine i) e =
      if i.1 = e then Ball.unit i.2 else 0 := by
    ext j
    split
    next h => simp [Hue.channels,axisLine,Ball.unit,Prod.ext_iff,h]
    next h => simp [Hue.channels,axisLine,Prod.ext_iff,h]
  funext j
  simp only [Hue.spinRow,eq,Pi.neg_apply]
  split
  next h =>
    rw [turn_generator,if_neg (Ne.symm hb)]
    simp [Ball.unit,axisLine,Prod.ext_iff,h]
  next h => simp [axisLine,Prod.ext_iff,h]

theorem axis_even (g : GaugeFixed f) (i : AngleSlot N) (r : ℝ) :
    f (expPoint t ((-r) • axisLine i)) = f (expPoint t (r • axisLine i)) := by
  obtain ⟨h,m⟩ := axis_flip i
  have e : (-r) • axisLine i = Hue.spinRow h (r • axisLine i) := by
    rw [Hue.spin_scale,m,smul_neg,neg_smul]
  rw [e,Hue.exp_spin,g]

#print axioms axis_flip
#print axioms axis_even
end Retained
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
