import LoopTimeAuxWire
/-!
# Tensor traces and the closed auxiliary circuit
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

omit [DecidableEq I] [DecidableEq J] in
lemma tensor_product (A : T n → Mat I) (B : T n → Mat J) (t : T n) :
    partialProduct (fun r => A r ⊗ₖ B r) t =
    partialProduct A t ⊗ₖ partialProduct B t := by
  induction t using Fin.induction with
  | zero => rfl
  | succ r h => rw [first,first,first,h,mul_kronecker_mul]

lemma wire_product (x : Base N) (g : T n → Line N) (t : T n) :
    partialProduct (fun r => wire x (g r)⁻¹) t =
      wire x (follow 1 g t * g t)⁻¹ := by
  induction t using Fin.induction with
  | zero => simp [follow_zero,partialProduct]
  | succ r h =>
    rw [first,h,follow_succ,← rep_mul (wire_rotation x),← _root_.mul_inv_rev]

omit [DecidableEq I] in
lemma trace_pad (A : Mat I) : trace (pad A) = trace A + 1 := by
  simp [pad,trace,Fintype.sum_sum_type]

variable (e : (N 2).val = n+1)

lemma wire_trace (x : Base N) (U : Field N) :
    trace (partialProduct (fun t => wire x (line e U t)⁻¹) (Fin.last n)) =
      (winding e x U).val.trace + 1 := by
  rw [wire_product,wire,trace_pad]
  simp only [winding,loop,closing,stream,inv_one,mul_one]
  change ( _ : Mat Color)ᴴ.trace + 1 = _
  rw [trace_conjTranspose,real_trace]

end Aux
end Charge

#print axioms Charge.Aux.tensor_product
#print axioms Charge.Aux.wire_product
#print axioms Charge.Aux.trace_pad
#print axioms Charge.Aux.wire_trace

end YMCS.Torus.WilsonLoop.Time
