import LoopTimeAuxSDAxes
/-!
# Local nonvanishing and isotropic reduction on cubes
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

open Torus.Rigid WilsonFree

variable {β : ℝ}

theorem local_floor (d : EvenBox N) (b : 1 ≤ β) (k : ℕ) (z : Site N) :
    4/5 ≤ ‖plain β k (scalarAt z)‖ ∨ ∃ i, 4/5 ≤ ‖plain β k (axialAt z i)‖ := by
  have w := plain_equation d b k z
  rw [Fin.sum_univ_three] at w
  have h := norm_sub_le (2 * plain β k (scalarAt z))
    (plain β k (axialAt z 0) + plain β k (axialAt z 1) + plain β k (axialAt z 2))
  rw [w,norm_mul] at h
  norm_num at h
  by_contra! p
  linarith [p.1,p.2 0,p.2 1,p.2 2,
    norm_add_le (plain β k (axialAt z 0)) (plain β k (axialAt z 1)),
    norm_add_le (plain β k (axialAt z 0) + plain β k (axialAt z 1))
      (plain β k (axialAt z 2))]

lemma turn_zero : Rigid.turn cycle N 0 = 0 := by
  funext i
  obtain ⟨j,rfl⟩ := cycle.surjective i
  rw [Rigid.look]
  rfl

variable {m : ℕ+}

theorem cube_equation (d : EvenBox (fun _ => m)) (b : 1 ≤ β) (k : ℕ) :
    2 * plain β k (scalarAt (N:=fun _ => m) 0) -
      3 * plain β k (axialAt (N:=fun _ => m) 0 2) = 4 := by
  have a := axial_rotate (N:=fun _ => m) β k 0 2
  have c := axial_rotate (N:=fun _ => m) β k 0 1
  rw [turn_zero,show cycle 2 = 1 by decide] at a
  rw [turn_zero,show cycle 1 = 0 by decide] at c
  have u := plain_equation d b k 0
  have c' : plain β k (axialAt (N:=fun _ => m) 0 1) =
      plain β k (axialAt (N:=fun _ => m) 0 0) := c
  have a' : plain β k (axialAt (N:=fun _ => m) 0 2) =
      plain β k (axialAt (N:=fun _ => m) 0 1) := a
  rw [Fin.sum_univ_three,← c',← a'] at u
  linear_combination u

end Aux
end Charge

#print axioms Charge.Aux.local_floor
#print axioms Charge.Aux.turn_zero
#print axioms Charge.Aux.cube_equation

end YMCS.Torus.WilsonLoop.Time
