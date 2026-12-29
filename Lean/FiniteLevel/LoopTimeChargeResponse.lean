import LoopTimeChargePointwise
/-!
# Dominated convergence to the exact physical response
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

variable (e : (N 2).val = n+1)

def response (β : ℝ) (k : ℕ) (f : Line N → ℂ) (x : Base N) (z : ℂ) :=
  ∫ b, twisted e β k f x z b ∂lawSample N

lemma response_limit (d : NoSelf N) (p : 0 ≤ β) (k : ℕ) {f : Line N → ℂ}
    (u : Continuous f) (x : Base N) (z : ℂ) :
    Tendsto (fun j => ∫ b, localize e β j k f x z b ∂lawSample N)
      atTop (𝓝 (response e β k f x z)) := by
  let C (b : Sample N) :=
    ‖f (loop e b)‖ * (ceilingCost N n β z * ‖(dirac b.1).det ^ k‖)
  have a : Continuous C :=
    ((u.comp (loop_cont e)).norm).mul
      (continuous_const.mul ((dirac_continuous.matrix_det.pow k).comp continuous_fst).norm)
  apply tendsto_integral_of_dominated_convergence (bound:=C)
  · exact fun j => ((localize_sep e p j k u x).cont z).aestronglyMeasurable
  · exact a.integrable_of_hasCompactSupport (.of_compactSpace _)
  · intro j
    refine Eventually.of_forall fun b => ?_
    rw [localize,norm_mul,norm_mul]
    have y := interaction_bound e p j x z b
    exact mul_le_mul_of_nonneg_left (mul_le_mul y (frozen_bound e p j k b) (norm_nonneg _)
      ((norm_nonneg _).trans y)) (norm_nonneg _)
  exact Eventually.of_forall (local_limit e d p k f x z)

end Charge

#print axioms Charge.response_limit

end YMCS.Torus.WilsonLoop.Time
