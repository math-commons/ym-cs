import JetRefineSources
/-!
# No inherited response on the first integration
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

namespace PairStep.Inherited.Resolution
open YMCS.Curvature.Jet
variable {k : ℤ} {s : PairStep k} {a : Inherited s} (v : Resolution a)

theorem zero_estimate (m : ℕ) :
    v.estimatedMean (fun _ => 0) m = 0 := by
  letI := v.prob 1
  have e : v.bondProbe (fun _ => 0) m = fun _ => 0 := by
    funext X
    simp [bondProbe,response,Probe.second,explore]
  simp only [estimatedMean,e,Probe.avg,Complex.zero_im]
  rw [Probe.ordinary _ (integrable_const _),integral_zero]

theorem zero_pair (j : Fin 2) (m : ℕ) :
    v.estimatedPair j (fun _ => 0) m = 0 := by
  letI := v.prob 2
  have e : v.markProbe (fun _ => 0) m = fun _ => 0 := by
    funext X
    simp [markProbe,response,Probe.second,explore]
  simp only [estimatedPair,e,Probe.cross,mul_zero,Probe.avg,Complex.zero_im]
  rw [Probe.ordinary _ (integrable_const _),integral_zero]

#print axioms zero_estimate
#print axioms zero_pair
end PairStep.Inherited.Resolution
end YMCS.Marked.XJ.Match.Compatible
end
