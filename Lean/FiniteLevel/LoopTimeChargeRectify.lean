import LoopTimeChargeReverse
/-!
# Cyclic trace of a rectangular matrix chain in reverse order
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

variable [DecidableEq I] [DecidableEq J] {n : ℕ}

lemma rectify (S : Mat I) (L : Fin (n+1) → Matrix I J ℂ)
    (R : Fin (n+1) → Matrix J I ℂ) :
    rprod (fun i => R i * S * L i) =
      R (Fin.last n) * rprod (fun i : Fin n => S * (L i.succ * R i.castSucc)) * S * L 0 := by
  induction n with
  | zero => simp [rprod]
  | succ n ih =>
    rw [rprod_snoc,ih (fun i => L i.castSucc) (fun i => R i.castSucc)]
    conv_rhs => rw [rprod_snoc]
    simp only [Matrix.mul_assoc]
    rfl

lemma close (S : Mat I) (L : Fin (n+1) → Matrix I J ℂ)
    (R : Fin (n+1) → Matrix J I ℂ) :
    trace (Bridge.product (fun i => R i * S * L i)) =
      trace ((L 0 * R (Fin.last n)) *
        (rprod (fun i : Fin n => S * (L i.succ * R i.castSucc)) * S)) := by
  rw [reverse_eq,rectify,trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Charge

#print axioms Charge.rectify
#print axioms Charge.close

end YMCS.Torus.WilsonLoop.Time
