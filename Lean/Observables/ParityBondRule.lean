import ParityBondJet
import ParityPolarState
/-!
# Recursion for the real connected-pair discrepancy

The transported error is evaluated at the Schur lift of the retained
field. The new errors are an explicit radial loss and one quadratic
angular series.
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
open Retained Torus.WilsonLoop.Marked

def pairGap {f : Frame r X z} (y : RealBond f) (m : f.Response) (α : ℝ)
    (A : f.Tangent) :=
  (Retained.jet y.ψ A).re - α^2 * (m.XY A - m.XY 0)


namespace Passage
variable (v : Passage r X z ρ) (T : v.Core) (ht : 0 < τ)
    (u : AngleSlot v.w.M → ℝ)
    {f g : v.first.Tangent → ℝ}
open YMCS.Degrees
variable (a : Reference v.first) (m : v.first.Response)
    (q : Resolution ((v.w.step v.d).otherCarry
      ((v.w.rawPair v.d a).fixed 0) ((v.w.rawPair v.d a).fixed 1)))
    (b : Paired a m α)
open YMCS.SeriesGradient
variable (y : RealBond v.first) (e : m.Quadratic)
local instance bondMeasure {M : Shape} : MeasurableSpace (Space2 l M) := borel _
local instance bondBorel {M : Shape} : BorelSpace (Space2 l M) := ⟨rfl⟩

include e in
lemma gaussian_bond (A : v.last.Tangent) :
    let n := m.advance (v.edgeOf ht (v.form T)).K
    n.XY A - n.XY 0 = (m.XY (lowLift v.w.D A) - m.XY 0) + v.newPair T ht m A := by
  let K := (v.edgeOf ht (v.form T)).K
  have d : K.mean m.XY A - K.mean m.XY 0 = m.XY (lowLift v.w.D A) - m.XY 0 :=
    quadratic_mean (YMCS.Curvature.Block.Route.lowMap v.w.D)
      (YMCS.Curvature.Block.Route.highMap (v.form T)) m.xy e.xy A
  change (K.mean m.XY A + K.pair m.X m.Y A - (K.mean m.XY 0 + K.pair m.X m.Y 0)) -
      (m.advance K).XY 0 = _ + (K.pair m.X m.Y A - K.pair m.X m.Y 0)
  rw [(m.centered K).1,← d]
  ring

include b e q in
theorem error_step :
    ∃ F : Series (AngleSlot v.w.M), PairRemainder (v.w.step v.d) F ∧
      ∀ A : v.last.Tangent,
      pairGap (v.w.nextBond v.d v.e a y v.exactStep)
        (m.advance (v.edgeOf ht (v.form T)).K) α A =
        pairGap y m α (lowLift v.w.D A) +
        α^2 * (Ball.factor v.radius - 1) * v.newPair T ht m A +
        (evaluateReal F (Retained.direction p.t A)).re := by
  obtain ⟨F,k,d⟩ := v.crossing_jet T ht a m q b
  refine ⟨F,k,fun A => ?_⟩
  have j := v.ref_jet ht a y A
  rw [d] at j
  have h := congrArg Complex.re j
  simp only [Complex.add_re,Complex.ofReal_re] at h
  refine (congrArg₂ (· - ·) h (congrArg (α^2 * ·) (gaussian_bond v T ht m e A))).trans ?_
  unfold pairGap
  ring

#print axioms gaussian_bond
#print axioms error_step
end Passage
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
