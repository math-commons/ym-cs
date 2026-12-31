import ParityMovingCoefficients
/-!
# Exact extraction of two low powers from the normalized reference covariance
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


open YMCS.Degrees YMCS.MeanSeries
namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet YMCS.Curvature.Scales
variable {s : PairStep 1} {a : Inherited s} (v : Resolution a)

open YMCS.Marked.Rows YMCS.Occurrence

open Carry.Retained Torus.ParityClover.Bare
variable (u : AngleSlot s.M → ℝ)

open Response Carry ScoreRows
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
variable (c : v.Shared) (hu : Propagation.Box u)
    (realMarks : ∀ i U V, (s.φ i U).im = (s.φ i V).im)

def firstRay (i : Fin 2) (t : ℝ) (X : Tagged s.l s.M) :=
  (scaledHigh v u i t (BoundMarks.highClip v.P X)).re

def phaseRay (t : ℝ) (X : Tagged s.l s.M) :=
  (mixedSlope v u (BoundMarks.highClip v.P X) t).im

def markRay (i : Fin 2) (t : ℝ) (X : Tagged s.l s.M) :=
  s.w i * (v.fromPart u (some i) 2 t X).re

def weightRay (t : ℝ) (X : Tagged s.l s.M) := (v.withWeight u t X).im

def meanRay (i : Fin 2) (t : ℝ) :=
  s.w i * (∫ X, v.withMark u i t X ∂v.highLaw).re

def normalizedRay (t : ℝ) :=
  connectedFour v.highLaw (v.firstRay u 0 t) (v.firstRay u 1 t) (v.phaseRay u t)
    (v.markRay u 0 t) (v.markRay u 1 t) (v.weightRay u t) (v.meanRay u 0 t) (v.meanRay u 1 t)

theorem first_factor (i : Fin 2) (t : ℝ) :
    (fun X => s.w i * realHigh v.probes v.P BoundMarks.tag (hereFactors s (t • u))
      v.spare i 1 X) = fun X => t * v.firstRay u i t X := by
  funext X
  have y := congrArg Complex.re (congrFun (load_linear v u i t) (BoundMarks.highClip v.P X))
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at y
  rw [realHigh,high_eq]
  exact y

set_option maxHeartbeats 1200000 in
include c hu realMarks in
theorem direct_factor {t : ℝ} (ht : |t| ≤ 1) (z : ‖t • u‖ ≤ s.p.c) :
    (v.directAt 6 (t • u)).im = t^2 * v.normalizedRay u t := by
  let a := fun i => realHigh v.probes v.P BoundMarks.tag (hereFactors s (t • u)) v.spare i
  let h := v.backgroundDrift (t • u)
  let m := fun i => (∫ X, v.withMark u i t X ∂v.highLaw).re
  have f : h = fun X => t * v.phaseRay u t X := funext fun X => v.drift_scaled X c hu ht
  rw [v.direct_phase z realMarks]
  change s.w 0 * s.w 1 * connectedFour v.highLaw (a 0 1) (a 1 1) h (a 0 2) (a 1 2)
      (v.weightRay u t) (m 0) (m 1) = _
  rw [← connected_fields,f]
  unfold a
  rw [v.first_factor, v.first_factor, connected_linear]
  rfl

#print axioms first_factor
#print axioms direct_factor
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
