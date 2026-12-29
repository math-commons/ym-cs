import LoopTimeChargeTest
/-!
# Insert a matrix on a single step of a cyclic trace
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


variable [DecidableEq I] [DecidableEq J] {n : ℕ}

lemma splice (S : Mat I) (L : Fin (n+1) → Matrix I J ℂ)
    (R : Fin (n+1) → Matrix J I ℂ) :
    trace (Bridge.product (fun i => R i * (if i = 0 then S else 1) * L i)) =
      trace ((L 0 * R (Fin.last n)) *
        (rprod (fun i : Fin n => L i.succ * R i.castSucc) * S)) := by
  have e := close 1 (fun i => (if i = 0 then S else 1) * L i) R
  simp only [Matrix.mul_one,ite_true,Fin.succ_ne_zero,ite_false,Matrix.one_mul] at e
  simp only [Matrix.mul_assoc] at e ⊢
  rw [trace_mul_comm] at e
  simpa only [Matrix.mul_assoc] using e

#print axioms splice

end Pulse
end YMCS.Torus.WilsonLoop.Time
