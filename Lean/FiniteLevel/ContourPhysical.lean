import ContourDeletion
import Conditioned
/-!
# Uniform rooted logarithm on conditioned angular balls for complex interactions
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour

open MeasureTheory Metric ProbabilityTheory Monomials Conditioned
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
variable {ι α R : Type*} [LinearOrder ι] [Fintype ι] [NormedCommRing R]
    [MeasurableSpace R] (D : Data ι α E R)

open scoped Ring

theorem physical [DecidableEq α] [Countable α]
    [NormOneClass R] [NormedAlgebra ℝ R] [NormedAlgebra ℚ R]
    [CompleteSpace R] [BorelSpace R] [SecondCountableTopology R]
    {r : ℝ} (hr : 0 < r) (dim : Module.finrank ℝ E = 3)
    (same : ∀ x ∈ closedBall (0:E) r, D.Q x = max 1 ‖x‖)
    (T : Test D) (small : T.C*T.u ≤ 1/1048576) {x : ι} {A : Finset ι} (hx : x ∈ A) :
    let I := ∫ X, NormedSpace.exp (D.sum A X) ∂product μ r
    let J := ∫ X, NormedSpace.exp (D.sum (A.erase x) X) ∂product μ r
    let z := I * J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧ Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
    ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ D.s^2 := by
  letI := prob μ hr
  letI : IsProbabilityMeasure (product (ι := ι) μ r) := by unfold product; infer_instance
  have ind : Owner.Lists.Independent (product (ι := ι) μ r) :=
    iIndepFun_pi (μ := fun _ : ι => law μ r) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  exact high_log T ind 0 (ν := law μ r)
    (fun i => (measurePreserving_eval (fun _ : ι => law μ r) i).map_eq)
    (bell_integrable D) (moment μ D hr dim same) small hx

#print axioms physical

end YMCS.Contour
