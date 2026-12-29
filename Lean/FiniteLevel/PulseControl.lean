import PulseLimit
import PulseSmall
/-!
# A finite-level local change-of-action estimate in the signed interacting theory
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

def shifted (β : ℝ) (k : ℕ) (x : Base N) (z : ℂ) :=
  ∫ b, change e β x z b * density β k b.1 ∂lawSample N

lemma shifted_limit (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) (x : Base N) (z : ℂ) :
    Tendsto (fun j => ∫ b, perturbed e β j k x z b ∂lawSample N)
      atTop (𝓝 (shifted e β k x z)) := by
  let C := ∏ t : Fin (n+1), ∏ _ : Plane.Edge N,
    Real.exp (β * (1+Real.cosh (timed t z).re))
  have a : Continuous (fun b : Sample N => C * ‖(dirac b.1).det ^ k‖) :=
    continuous_const.mul ((dirac_continuous.matrix_det.pow k).comp continuous_fst).norm
  apply tendsto_integral_of_dominated_convergence
    (bound:=fun b => C * ‖(dirac b.1).det ^ k‖)
  · exact fun j => ((sep e p j k x).cont z).aestronglyMeasurable
  · exact a.integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro j
    refine Eventually.of_forall fun b => ?_
    rw [perturbed,norm_mul]
    have y : ‖block e β j x z b‖ ≤ C := by
      simp only [block,C,norm_prod]
      refine prod_le_prod (fun _ _ => prod_nonneg (fun _ _ => norm_nonneg _))
        (fun i _ => prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => ?_)
      exact poly_bound p _ (deformed_bound _ _ _ _ _ _ _)
    exact mul_le_mul y (frozen_bound e p j k b) (norm_nonneg _) ((norm_nonneg _).trans y)
  exact Eventually.of_forall (pointwise e d p k x z)

lemma baseline (β : ℝ) (k : ℕ) (x : Base N) : shifted e β k x 0 = Z N β k := by
  simp only [shifted,change,sub_self,mul_zero,Complex.exp_zero,prod_const_one,one_mul]
  rw [lawSample,integral_fun_fst]
  simp [Z]

theorem control (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) (x : Base N) {z : ℂ}
    (v : 2*k*‖z‖ ≤ 1) :
    ‖shifted e β k x z - Z N β k‖ ≤ 2*(2*k*‖z‖) * (Z N β k).re := by
  rw [← baseline e β k x]
  have h := shifted_limit e d p k x
  refine le_of_tendsto_of_tendsto ((h z).sub (h 0)).norm
    ((Complex.continuous_re.continuousAt.tendsto.comp (h 0)).const_mul _)
    (Eventually.of_forall fun j => ?_)
  exact (test_form p j k n x).control ((sep e p j k x).entire _)
    (reblocked e d p j k x) v

#print axioms shifted_limit
#print axioms baseline
#print axioms control

end Pulse
end YMCS.Torus.WilsonLoop.Time
