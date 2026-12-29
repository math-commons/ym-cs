import LoopTimeChargeHead
/-!
# A reverse-order finite product with a free endpoint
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

variable [DecidableEq I] {n : ℕ}

def rprod : {r : ℕ} → (Fin r → Mat I) → Mat I
  | 0,_ => 1
  | _+1,A => rprod (fun i => A i.succ) * A 0

lemma rprod_zero (A : Fin 0 → Mat I) : rprod A = 1 := rfl

lemma rprod_cons (A : Fin (n+1) → Mat I) :
    rprod A = rprod (fun i : Fin n => A i.succ) * A 0 := rfl

lemma rprod_snoc (A : Fin (n+1) → Mat I) :
    rprod A = A (Fin.last n) * rprod (fun i : Fin n => A i.castSucc) := by
  induction n with
  | zero => simp [rprod]
  | succ n ih =>
    rw [rprod_cons,ih,rprod_cons,← Matrix.mul_assoc]
    rfl

lemma rprod_cont : Continuous (fun x : Fin n → Mat I => rprod x) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    simp_rw [rprod_cons]
    exact (ih.comp (continuous_pi fun i => continuous_apply i.succ)).matrix_mul (continuous_apply 0)

end Charge

#print axioms Charge.rprod_zero
#print axioms Charge.rprod_cons
#print axioms Charge.rprod_snoc
#print axioms Charge.rprod_cont

end YMCS.Torus.WilsonLoop.Time
