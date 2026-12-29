import LoopStepWord
/-!
# Haar integration of the commutator in its first letter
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

lemma first_mean (Y : SU) : (∫ X : SU, value X Y ∂haar) = tr Y^2 := by
  haveI := Charge.right_invariant haar
  let f : SU → ℂ := fun X => value X Y
  have c : Continuous f := by
    let g : SU → SU × SU := fun X => (X,Y)
    have s : Continuous g := by unfold g; fun_prop
    change Continuous ((Function.uncurry value) ∘ g)
    exact continuous_value.comp s
  have i (Q : SU) : Integrable (fun X => f (X*Q)) haar :=
    (c.comp (show Continuous (fun X : SU => X*Q) by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have d : Integrable f haar := c.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  have h : (∫ X, f X + f (X*j) + f (X*k) + f (X*(j*k)) ∂haar) =
      ∫ _ : SU, 4*tr Y^2 ∂haar := by
    exact integral_congr_ae (Eventually.of_forall (fun X => average_value X Y))
  rw [integral_add (show Integrable (fun X => f X + f (X*j) + f (X*k)) haar
      from (d.add (i j)).add (i k)) (i (j*k)),
    integral_add (show Integrable (fun X => f X + f (X*j)) haar from d.add (i j)) (i k),
    integral_add d (i j),integral_mul_right_eq_self f,integral_mul_right_eq_self f,
    integral_mul_right_eq_self f,integral_const,probReal_univ,one_smul] at h
  change (∫ X, f X ∂haar) = _
  linear_combination h/4

end Word
end Step

#print axioms Step.Word.first_mean

end YMCS.Torus.WilsonLoop.Time
