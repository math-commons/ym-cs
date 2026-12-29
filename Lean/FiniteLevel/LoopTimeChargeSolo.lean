import LoopTimeChargeExpectation
/-!
# One-line Wilson character means are nonnegative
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

def single (x : Base N) (m : ℕ) := fun g : Line N => monomial m (g x)

lemma single_pos (m : ℕ) : PositiveType (single x m) :=
  ((entry_pos x).pow m)

lemma single_read (β : ℝ) (k m : ℕ) :
    measured e β k (single x m) = expectation β k (observable e x m) := by
  rw [measured_eq e β k (single_pos _ _).cont]
  apply congrArg
  funext U
  simp only [single,loop_conjugated]
  exact site_integral x ((monomial_cont m).comp (orbit_cont _))

lemma average_pos_charge (d : EvenBox N) (p : 1 ≤ β) (k m : ℕ) :
    0 ≤ expectation β k (observable e x m) := by
  rw [← single_read]
  exact measured_pos e d p k (single_pos _ _)

end Charge

#print axioms Charge.single_pos
#print axioms Charge.single_read
#print axioms Charge.average_pos_charge

end YMCS.Torus.WilsonLoop.Time
