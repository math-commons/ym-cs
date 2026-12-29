import SchurRouteLaw
import WilsonComparison
/-!
# Projection of standard Gaussian noise and a uniform subspace moment bound
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block

open scoped RealInnerProductSpace

open ProbabilityTheory MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem projected_gaussian (S : Submodule ℝ E) :
    (stdGaussian E).map S.orthogonalProjectionOnto = stdGaussian S := by
  apply Measure.ext_of_charFun
  funext t
  have e := charFun_stdGaussian (t : E)
  rw [charFun_apply] at e
  rw [charFun_stdGaussian,charFun_apply,integral_map
    S.orthogonalProjectionOnto.continuous.aemeasurable (by fun_prop)]
  simp only [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  exact e

theorem std_integrable (n : ℕ) :
    Integrable (fun z : E => ‖z‖^n) (stdGaussian E) :=
  (IsGaussian.memLp_id (stdGaussian E) (n:ENNReal) (by simp)).integrable_norm_pow'

theorem subspace_moment (S : Submodule ℝ E) (n : ℕ) :
    (∫ z : S, ‖z‖^n ∂stdGaussian S) ≤ ∫ z, ‖z‖^n ∂stdGaussian E := by
  rw [← projected_gaussian S, integral_map S.orthogonalProjectionOnto.continuous.aemeasurable
    (by fun_prop)]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) (std_integrable n)
    (ae_of_all _ fun x => pow_le_pow_left₀ (norm_nonneg _) (S.norm_orthogonalProjectionOnto_apply_le x) n)

#print axioms projected_gaussian
#print axioms std_integrable
#print axioms subspace_moment

end YMCS.Curvature.Block
