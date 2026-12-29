import LoopTimeChargeRows
/-!
# Order agreement with the fermion transfer convention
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

variable {n : ℕ} [DecidableEq I]
open WilsonSlice TimeCycle

omit [DecidableEq I] in
lemma truncate (A : Fin (n+1+1) → Mat I) (i : Fin (n+1)) :
    partialProduct A i.castSucc =
      partialProduct (fun t : Fin (n+1) => A t.castSucc) i := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.castSucc_succ,first,first,ih]
    rfl

lemma reverse_eq (A : Fin (n+1) → Mat I) :
    Bridge.product A = rprod A := by
  induction n with
  | zero => simp [Bridge.product,rprod,partialProduct]
  | succ n ih =>
    rw [Bridge.product,← Fin.succ_last,first,truncate,← Bridge.product,ih,rprod_snoc A,Fin.succ_last]

end Charge

#print axioms Charge.truncate
#print axioms Charge.reverse_eq

end YMCS.Torus.WilsonLoop.Time
