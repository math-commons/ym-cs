import LoopTimeChargeLocal
/-!
# Reading the analytic plaquette product at every real rotation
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

def NoSelf (N : Shape) := ∀ i : Plane.Edge N, src i ≠ dst i

variable (e : (N 2).val = n+1)

lemma interaction_angle (d : NoSelf N) (β : ℝ) (j : ℕ) (x : Base N) (t : ℝ) (b : Sample N) :
    interaction e β j x (angle t) b =
      kernel (Bridge.rotate src dst) (bond β j) (source e b)
        (twist (pin x t)⁻¹ (frame e b) (stream e b)) := by
  refine prod_congr rfl (fun s _ => prod_congr rfl fun i _ => ?_)
  rw [spot,← bent x i (d i),poly_agree]
  rfl

lemma interaction_zero (d : NoSelf N) (β : ℝ) (j : ℕ) (x : Base N) (b : Sample N) :
    interaction e β j x 0 b =
      kernel (Bridge.rotate src dst) (bond β j) (source e b) (stream e b) := by
  simpa [angle,pin_zero,twist_one] using interaction_angle e d β j x 0 b

end Charge

#print axioms Charge.interaction_angle
#print axioms Charge.interaction_zero

end YMCS.Torus.WilsonLoop.Time
