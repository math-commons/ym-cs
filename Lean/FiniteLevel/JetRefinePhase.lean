import JetRefineTotal
/-!
# Only imaginary readings enter opposite a stationary real mark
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

namespace Probe
open YMCS.Curvature.Jet
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g a : Ω → ℂ} {K C : ℝ}

omit [IsProbabilityMeasure μ] in
lemma mean_congr (e : ∀ X, (g X).im = (a X).im) : avg μ g = avg μ a :=
  congrArg (upper μ) (funext e)

omit [IsProbabilityMeasure μ] in
lemma cross_congr (b : Integrable f μ) (r : ∀ X, (f X).im = 0)
    (e : ∀ X, (g X).im = (a X).im) :
    cross μ f g = cross μ f a := by
  apply mean_congr
  intro X
  simp only [centered,Complex.mul_im,e,r,Complex.sub_im,Response.im_avg b,
    integral_zero,sub_zero,zero_mul,add_zero]

lemma same_second {x y : ℝ → ℂ} (h : ℝ) (e : ∀ z, (x z).im = (y z).im) :
    (second x h).im = (second y h).im := by
  simp [second,Complex.div_im,pow_two,e]

#print axioms cross_congr
#print axioms same_second
end Probe
end YMCS.Marked.XJ.Match.Compatible
end
