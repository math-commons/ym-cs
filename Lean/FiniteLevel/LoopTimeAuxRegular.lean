import LoopTimeAuxStep
/-!
# Exact ordered trace for a regular Wilson cycle and arbitrary sources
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

open WilsonSlice
variable (B C W : T n → Mat I) (v w : T n → Matrix (X I) Unit ℂ)
    (u : T n → Matrix Unit (X I) ℂ)
def sourceDet := det (markedCycle (fun t => WilsonSlice.pivot (B t) (C t) (W t))
  (fun t => WilsonSlice.incoming (B t) (C t)) v w u)

def lineTrace := trace (partialProduct
  (fun t => insertedStep (B t) (C t) (W t) (v t) (w t) (u t)) (Fin.last n))

lemma source_regular (e : Even (Fintype.card I)) (d : ∀ t, (W t).det=1)
    (r : ∀ t, W t * (W t)ᴴ = 1) (h : ∀ t, IsUnit (B t)) :
    2 * sourceDet B C W v w u = lineTrace B C W v w u := by
  rw [sourceDet,marked_trace _ _ _ _ _ (fun t => advance (B t) (C t) (W t))
    (fun t => WilsonSlice.send _ _ _ (r t) (h t)),lineTrace]
  simp_rw [fun t => factor_step (B:=B t) (C t) (W t) (v t) (w t) (u t) e (d t) (h t)]

lemma line_cont : Continuous (fun A : T n → Mat I => lineTrace A C W v w u) := by
  apply Continuous.matrix_trace
  apply WholeTrace.partial_cont
  intro t
  unfold insertedStep
  refine Continuous.matrix_mul (Continuous.matrix_mul continuous_const ?_) continuous_const
  have h : Continuous (fun A : T n → Mat I => (A t,C t)) :=
    (continuous_apply t).prodMk continuous_const
  exact (sheet_cont (I:=I)).comp h

end Aux
end Charge

#print axioms Charge.Aux.source_regular
#print axioms Charge.Aux.line_cont

end YMCS.Torus.WilsonLoop.Time
