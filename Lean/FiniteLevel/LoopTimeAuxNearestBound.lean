import LoopTimeAuxNearest
/-!
# Volume-independent signed local fermion estimates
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

variable (d : EvenBox N) (b : 1 ≤ β) (k : ℕ)
  (a : ∀ i, Continuous (f i)) (u : ∀ i X, ‖f i X‖ ≤ 1)
include d b a u

theorem local_bound : ‖lineMean e β k f (localPair e x p q s)‖ ≤ 12 := by
  cases q
  · obtain ⟨t,rfl⟩ := (finRotate _).surjective s
    rw [local_lower]
    exact reverse_bound e x p false _ _ d b k a u
  rw [local_upper]
  exact physical_bound e x p true _ _ d b k a u

theorem next_bound : ‖lineMean e β k f (nextPair e x p s)‖ ≤ 12 := by
  rw [next_pair]
  exact physical_bound e x p false _ _ d b k a u

theorem prev_bound : ‖lineMean e β k f (prevPair e x p t)‖ ≤ 12 := by
  rw [prev_pair]
  exact reverse_bound e x p true _ _ d b k a u

end Aux
end Charge

#print axioms Charge.Aux.local_bound
#print axioms Charge.Aux.next_bound
#print axioms Charge.Aux.prev_bound

end YMCS.Torus.WilsonLoop.Time
