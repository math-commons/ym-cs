import LoopTimeAuxSDAxial
/-!
# Every direction has a nonpositive hopping response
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

variable (e : (N 2).val = n+1)

variable (x y : Base N) (p q : Bool) (s t : T n)

open Track Interlace
variable {β : ℝ} {f : T n → Links N → ℂ}

open Beam

variable (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
include d b

lemma every_axis (i : Axis) : plain β k (axialAt (N:=N) 0 i) ≤ 0 := by
  have w : EvenBox (N ∘ cycle) := fun j => d (cycle j)
  have y : EvenBox ((N ∘ cycle) ∘ cycle) := fun j => w (cycle j)
  have r {M : Shape} (j : Axis) :
      plain β k (axialAt (N:=M) 0 (cycle j)) =
        plain β k (axialAt (N:=M ∘ cycle) 0 j) := by
    rw [axial_rotate (N:=M),turn_zero]
  have tri : i=cycle (cycle 2) ∨ i=cycle 2 ∨ i=2 := by fin_cases i <;> decide
  rcases tri with rfl|rfl|rfl
  · rw [r,r]
    exact (local_positive y b k).2
  · rw [r]
    exact (local_positive w b k).2
  exact (local_positive d b k).2

theorem endpoints (e : (N 2).val = n+1) :
    2 * (Beam.profile e true 0 β k 0 + reverseProfile e false 0 β k (Fin.last n)) +
    (Beam.profile e false 0 β k 0 + reverseProfile e true 0 β k (Fin.last n)) ≤ 4 := by
  rw [← scalar_profile,← axial_profile,← plain_equation d b k (0:Site N),
    Fin.sum_univ_three,← sub_eq_add_neg]
  exact sub_le_sub_left (add_le_of_nonpos_left
    (add_nonpos (every_axis d b k _) (every_axis d b k _))) _

end Aux
end Charge

#print axioms Charge.Aux.every_axis
#print axioms Charge.Aux.endpoints

end YMCS.Torus.WilsonLoop.Time
