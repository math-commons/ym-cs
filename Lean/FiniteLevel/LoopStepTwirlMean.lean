import LoopStepWordMean
/-!
# Haar mean of a single traced commutator
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Word

lemma square_mean : (∫ X : SU, tr X^2 ∂haar) = 1/4 := by
  let f : SU → ℂ := fun X => tr X^2
  have c : Continuous f := continuous_tr.pow 2
  have i (Q : SU) : Integrable (fun X => f (Q*X)) haar :=
    (c.comp (show Continuous (fun X : SU => Q*X) by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have d : Integrable f haar := c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h : (∫ X, f X + f (j*X) + f (k*X) + f ((j*k)*X) ∂haar) =
      ∫ _ : SU, (1:ℂ) ∂haar := by
    exact integral_congr_ae (Eventually.of_forall average_tr)
  rw [integral_add (show Integrable (fun X => f X + f (j*X) + f (k*X)) haar
      from (d.add (i j)).add (i k)) (i (j*k)),
    integral_add (show Integrable (fun X => f X + f (j*X)) haar from d.add (i j)) (i k),
    integral_add d (i j),integral_mul_left_eq_self f,integral_mul_left_eq_self f,
    integral_mul_left_eq_self f,integral_const,probReal_univ,one_smul] at h
  change (∫ X, f X ∂haar) = _
  linear_combination h/4

theorem commutator_mean :
    (∫ Y, ∫ X, value X Y ∂haar ∂haar) = 1/4 := by
  simp_rw [first_mean]
  exact square_mean

end Word
end Step

#print axioms Step.Word.square_mean
#print axioms Step.Word.commutator_mean

end YMCS.Torus.WilsonLoop.Time
