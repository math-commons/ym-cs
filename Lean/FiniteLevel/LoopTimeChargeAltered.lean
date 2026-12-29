import LoopTimeChargeCellProduct
/-!
# The exact determinant on the transported temporally twisted field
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

variable (x : Base N)

open WilsonSlice

def altered (t : ℝ) (b : Sample N) :=
  assemble e (source e b,twist (pin x t) (frame e b) (stream e b))

lemma altered_slices (t : ℝ) (b : Sample N) :
    Plane.links e (altered e x t b) = source e b ∧
      line e (altered e x t b) = twist (pin x t) (frame e b) (stream e b) :=
  Prod.mk.inj (Plane.restore _ _)

def spinAt (z : ℂ) (b : Sample N) (t : Fin (n+1)) :=
  turn (colour (frame e b t * stream e b t)) * energy (modes (placed x)) z *
    turn (colour (frame e b t)⁻¹) * Plane.M (source e b t)

def spinTest (z : ℂ) (b : Sample N) :=
  trace (Bridge.product (spinAt e x z b))

lemma turn_twist (a v : Line N) (t : ℝ) :
    turn (colour (a⁻¹ * (pin x t * (a*v)))) =
      turn (colour (a*v)) * energy (modes (placed x)) (angle t) * turn (colour a⁻¹) := by
  rw [turn_rev,turn_rev (pin x t),pin_colour]
  apply congrArg (fun Z => turn (colour (a*v)) * Z * turn (colour a⁻¹))
  refine (turn_energy (placed x) t).trans ?_
  congr 1
  exact Subsingleton.elim _ _

lemma spinTest_angle (t : ℝ) (b : Sample N) :
    spinTest e x (angle t) b = (dirac (altered e x t b)).det := by
  rw [trace_identity e,(altered_slices e x t b).1,(altered_slices e x t b).2]
  rw [spinTest,← Bridge.product]
  apply congrArg trace
  apply congrArg Bridge.product
  funext u
  rw [spinAt,twist,turn_twist]

end Charge

#print axioms Charge.turn_twist
#print axioms Charge.altered_slices
#print axioms Charge.spinTest_angle

end YMCS.Torus.WilsonLoop.Time
