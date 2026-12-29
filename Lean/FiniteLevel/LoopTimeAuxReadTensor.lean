import LoopTimeAuxSigns
/-!
# A color endpoint pair in a tensor transfer factors before summation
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

variable (W M : T n → Mat I) (p : Bool) (s t : T n) (V H : Mat I)

variable (Z D : T n → Mat J) (A B : Mat J)

omit [Fintype I] [Fintype J] in
lemma hit_tensor (r : T n) :
    hit s (V ⊗ₖ A) r = hit s V r ⊗ₖ hit s A r := by
  by_cases u : r=s <;> simp [hit,u]

omit [DecidableEq I] [DecidableEq J] in
lemma tick_tensor (U S : Mat I) (R T : Mat J) :
    tick p (U ⊗ₖ R) (S ⊗ₖ T) (V ⊗ₖ A) =
      tick p U S V ⊗ₖ tick p R T A := by
  cases p <;> simp [tick,mul_kronecker_mul]

lemma read_tensor :
    readOp (fun r => W r ⊗ₖ Z r) (fun r => M r ⊗ₖ D r) p s t (V ⊗ₖ A) (H ⊗ₖ B) =
    readOp W M p s t V H * readOp Z D p s t A B := by
  simp only [readOp,hit_tensor,tick_tensor,← mul_kronecker_mul,Bridge.product,
    tensor_product,trace_kronecker]

end Aux
end Charge

#print axioms Charge.Aux.hit_tensor
#print axioms Charge.Aux.tick_tensor
#print axioms Charge.Aux.read_tensor

end YMCS.Torus.WilsonLoop.Time
