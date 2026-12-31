import JetRefineUpper
/-!
# Replacing one weighted argument in an odd Gaussian covariance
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

def avg (g : Ω → ℂ) := upper μ (fun X => (g X).im)

def centered (f : Ω → ℂ) (X : Ω) := f X - ∫ u, f u ∂μ

def cross (f g : Ω → ℂ) := avg μ (fun X => centered μ f X * g X)

theorem mean_error (hg : Integrable g μ) (h : ∀ X, ‖g X - a X‖ ≤ C) :
    |(∫ X, g X ∂μ).im - avg μ a| ≤ C := by
  rw [Response.im_avg hg]
  exact bracket μ hg.im (fun X => (Complex.abs_im_le_norm _).trans (h X))

lemma center_bound (hf : ∀ X, ‖f X‖ ≤ K) (X : Ω) :
    ‖centered μ f X‖ ≤ 2*K := by
  have h := norm_integral_le_of_norm_le_const (μ:=μ) (f:=f) (C:=K)
    (Eventually.of_forall hf)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hf X) (by simpa using h))

omit [IsProbabilityMeasure μ] in
lemma product (b : Integrable f μ) (hf : ∀ X, ‖f X‖ ≤ K) (hg : Integrable g μ) :
    Integrable (fun X => f X * g X) μ :=
  hg.bdd_mul b.aestronglyMeasurable (Eventually.of_forall hf)

omit [IsProbabilityMeasure μ] in
lemma centering (b : Integrable f μ) (hf : ∀ X, ‖f X‖ ≤ K) (hg : Integrable g μ) :
    YMCS.Curvature.Jet.covariance μ f g = ∫ X, centered μ f X * g X ∂μ := by
  simp only [centered,sub_mul]
  rw [integral_sub (product μ b hf hg) (hg.const_mul _),integral_const_mul]
  rfl

theorem covariance_error (b : Integrable f μ) (hf : ∀ X, ‖f X‖ ≤ K)
    (hg : Integrable g μ) (h : ∀ X, ‖g X - a X‖ ≤ C) :
    |(YMCS.Curvature.Jet.covariance μ f g).im - cross μ f a| ≤ 2*K*C := by
  rw [centering μ b hf hg]
  apply mean_error μ (product μ (b.sub (integrable_const _)) (center_bound μ hf) hg)
  intro X
  change ‖centered μ f X * g X - centered μ f X * a X‖ ≤ _
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (center_bound μ hf X) (h X) (norm_nonneg _) ((norm_nonneg _).trans (center_bound μ hf X))

#print axioms mean_error
#print axioms covariance_error
end Probe
end YMCS.Marked.XJ.Match.Compatible
end
