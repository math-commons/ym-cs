import ParityProfileForm
/-!
# Linearity of the two Gaussian responses in bounded phase probes
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Flow
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet YMCS.Curvature.Jet.Sparse
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited Bare
open Filter
open scoped Topology
variable {s : PairStep 1} {a : PairStep.Inherited s} (v : Resolution a)
    (T : CoreForm s.E s.p.t 0) {S : Finset (Free s.l s.M)} (X : Modes s.l s.M)


open YMCS.Curvature.Jet.Response

namespace Contraction
variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] (μ : Measure Ω) [IsFiniteMeasure μ]
    (U : ι → Ω → ℝ) (c : ι → ℝ) {f g : Ω → ℝ}

def combination (X : Ω) := ∑ i, c i * U i X

variable (ok : ∀ i, Measurable (U i)) (cap : ∀ i, ∃ C : ℝ, ∀ X, ‖U i X‖ ≤ C)
include ok cap

omit [IsFiniteMeasure μ] [Fintype ι] in
lemma product (hf : Integrable f μ) (i : ι) : Integrable (fun X => U i X * f X) μ := by
  obtain ⟨C,p⟩ := cap i
  exact hf.bdd_mul (ok i).aestronglyMeasurable (Eventually.of_forall p)

omit [IsFiniteMeasure μ] in
lemma contract (hf : Integrable f μ) :
    (∫ X, combination U c X * f X ∂μ) = ∑ i, c i * ∫ X, U i X * f X ∂μ := by
  simp only [combination,sum_mul,mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (product μ U ok cap hf i).const_mul (c i))]
  simp_rw [integral_const_mul]

lemma mean (hf : Integrable f μ) :
    cov μ (combination U c) f = ∑ i, c i * cov μ (U i) f := by
  have e := contract μ U c ok cap (integrable_const (1:ℝ))
  simp only [mul_one] at e
  simp only [cov,contract μ U c ok cap hf,e,sum_mul,mul_sub,sum_sub_distrib,mul_assoc]

lemma pair (hf : Integrable f μ) (hg : Integrable g μ)
    (hp : Integrable (fun X => f X * g X) μ) :
    third μ (combination U c) f g = ∑ i, c i * third μ (U i) f g := by
  simp only [third,mean μ U c ok cap hp,mean μ U c ok cap hf,mean μ U c ok cap hg,
    sum_mul,mul_sum,mul_sub,sum_sub_distrib,mul_assoc]
  simp only [mul_left_comm (∫ X, f X ∂μ) (c _)]

#print axioms mean
#print axioms pair
end Contraction
end YMCS.Torus.ParityClover.Flow
end
