import LoopTimeAuxBackLine
import TrackPhysical
/-!
# Gauge-projected reverse line with arbitrary bounded spatial spectators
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

def returned (U : Field N) :=
  readOp (fun i => carrier x (line e U i)⁻¹)
    (fun i => coupledWeight (Plane.links e U i)) p s t (emitGate p x) (absorbGate q x)

lemma returned_eq :
    returned e x p q s t = bareSpin e (carrier x) coupledWeight
      (before p s (emitGate p x)) (after p s t (emitGate p x) (absorbGate q x)) := by
  funext U
  rw [returned,read_rotate]
  rfl

theorem reverse_wire {S D : T n → Mat (Joint N)}
    (l : ∀ i g, Commute (S i) (carrier x g)) (r : ∀ i g, Commute (D i) (carrier x g))
    (h : ∀ i, Continuous (f i)) (v : ∀ i X, ‖f i X‖ ≤ 1)
    (d : EvenBox N) (b : 1 ≤ β) (k : ℕ) :
    ‖lineMean e β k f (bareSpin e (carrier x) coupledWeight S D)‖ ≤ cost S D * 6 := by
  have rep : Representation e (fun U => (2 * (dirac U).det) * circuits e [x] U)
      (carrier x) coupledWeight := by
    simpa [circuits] using carrier_rep e x
  have a := Track.normalized e l r h v d b k [x] rep
  simp only [Track.marked,remove_tests,List.length_cons,List.length_nil] at a
  norm_num [lineMean] at a ⊢
  exact a

end Aux
end Charge

#print axioms Charge.Aux.returned_eq
#print axioms Charge.Aux.reverse_wire

end YMCS.Torus.WilsonLoop.Time
