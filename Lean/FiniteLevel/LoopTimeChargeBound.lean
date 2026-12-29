import LoopTimeChargeRatio
/-!
# A compact integrable bound for every approximation order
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

def ceilingCost (N : Shape) (n : ℕ) (β : ℝ) (z : ℂ) :=
  ∏ _ : Fin (n+1), ∏ _ : Plane.Edge N, Real.exp (β * (1+Real.cosh z.re))

lemma interaction_bound (p : 0 ≤ β) (j : ℕ) (x : Base N) (z : ℂ) (b : Sample N) :
    ‖interaction e β j x z b‖ ≤ ceilingCost N n β z := by
  simp only [interaction,ceilingCost,norm_prod]
  refine prod_le_prod (fun _ _ => prod_nonneg (fun _ _ => norm_nonneg _))
    (fun i _ => prod_le_prod (fun _ _ => norm_nonneg _) fun t _ => ?_)
  exact poly_bound p _ (deformed_bound _ _ _ _ _ _ _)

lemma frozen_bound (p : 0 ≤ β) (j k : ℕ) (b : Sample N) :
    ‖frozen β j k (source e b) (stream e b)‖ ≤ ‖(dirac b.1).det ^ k‖ := by
  rw [source,stream,frozen_det,norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_prod]
  apply prod_le_one (fun _ _ => norm_nonneg _)
  intro t _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (area_pos p _ _).le]
  exact prod_le_one (fun _ _ => (plaquette_pos p _ _).le) (fun _ _ => plaquette_bound p _ _)

end Charge

#print axioms Charge.interaction_bound
#print axioms Charge.frozen_bound

end YMCS.Torus.WilsonLoop.Time
