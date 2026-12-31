import ParityResponseFields
import ParityFullThird
/-!
# Reading a Gaussian response before pushing the noise forward
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory
namespace YMCS.Curvature.Block.Matching
open YMCS.Curvature.Jet.Response

variable {Ω : Type} [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ResponseState.read (u : ResponseState E) (f : Ω → E) (μ : Measure Ω) (ν : Average E)
    (h : ∀ g, ν.eval g = ∫ x, g (f x) ∂μ) :
    u.response ν = (u.fields f).read μ := by
  simp only [response,Average.third,Average.cov,h,fields,ResponseFields.read,Function.comp_apply,
    third,cov]

open ProbabilityTheory YMCS.Conditioned
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] [MeasurableSpace G] [BorelSpace G] {ι : Type} [Fintype ι]
local notation "V" => PiLp 2 (fun _ : ι => G)

theorem full_eval_borel (f : V → ℝ) :
    (∫ y, f y ∂(@stdGaussian V _ _ _ (borel V))) =
      ∫ x, f (WithLp.toLp 2 x) ∂full ι G := by
  rw [← BorelSpace.measurable_eq (α:=V)]
  exact (full_eval f).symm

#print axioms ResponseState.read
#print axioms full_eval_borel
end YMCS.Curvature.Block.Matching
end
