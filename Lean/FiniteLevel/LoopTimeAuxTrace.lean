import LoopTimeAuxExterior
/-!
# The extended raw determinant as a trace with two separated endpoint insertions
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

variable (P Q : T n → Mat I) (v w : T n → Matrix I Unit ℂ) (u : T n → Matrix Unit I ℂ)

lemma raw_trace (M : T n → Mat I) (h : ∀ t, P t * M t = Q t) :
    (cycleMatrix P Q).det =
      trace (partialProduct (fun t => (P t).det • exterior (M t)) (Fin.last n)) := by
  rw [cycleMatrix,Ordered.raw M _ _ h]
  have a (t : T n) : (P t).det • exterior (M t) =
      blockDiagonal' (fun k : Fin (Fintype.card I+1) =>
        Ordered.dress M (fun u => (P u).det) k.val t) := by
    rw [exterior,← blockDiagonal'_smul]
    rfl
  simp_rw [a]
  rw [Bridge.sum_product,trace_blockDiagonal']
  rfl

theorem marked_trace (M : T n → Mat I) (h : ∀ t, P t * M t = Q t) :
    2 * (markedCycle P Q v w u).det =
      trace (partialProduct (fun t => (P t).det •
        exterior (extendedT (M t) (v t) (w t) (u t))) (Fin.last n)) := by
  rw [← enlarged_det,enlarged,raw_trace _ _ (fun t => extendedT (M t) (v t) (w t) (u t))
    (fun t => send (h t) _ _ _)]
  simp_rw [prefactor]

end Aux
end Charge

#print axioms Charge.Aux.raw_trace
#print axioms Charge.Aux.marked_trace

end YMCS.Torus.WilsonLoop.Time
