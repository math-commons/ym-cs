import LoopTimeAuxPhysicalLine
/-!
# The fundamental wire gives the inverse ordered segment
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

variable (v : T n → Line N) (x : Base N) (s t : T n) (p : Bool) (i j : Color)

lemma wire_idle (g : Line N) : ignite i * wire x g = ignite i := by
  ext (a|a) (b|b) <;>
    simp [ignite,idle,active,wire,pad,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.single]

lemma wire_out (g : Line N) : wire x g * release i = release i := by
  have h := congrArg Matrix.conjTranspose (wire_idle x i g⁻¹)
  rw [conjTranspose_mul,(wire_rotation x).inverse,inv_inv] at h
  exact h

lemma wire_entry (g : Line N) :
    trace (release j * (wire x g⁻¹ * ignite i)) = ((g x)⁻¹).val j i := by
  rw [← Matrix.mul_assoc,trace_mul_comm,← Matrix.mul_assoc,ignite,release,
    ignite,conjTranspose_single,star_one,Matrix.single_mul_single_same,
    trace_single_mul,one_mul,one_smul]
  rfl

lemma ordinary_tail :
    since s (fun r => wire x (v r)⁻¹) =
      fun r => wire x (tailLinks v s r)⁻¹ := by
  funext r
  by_cases h : s ≤ r
  · simp [since,h,tailLinks]
  simp [since,h,tailLinks,wire_one]

lemma wire_read :
    readOp (fun r => wire x (v r)⁻¹) 1 p s t (ignite i) (release j) =
      ((segment v s t x)⁻¹).val j i := by
  by_cases l : s ≤ t
  · rw [unwrapped _ _ _ _ _ _ (fun r => wire_idle _ _ _) (fun r => wire_out _ _ _) l,
      ordinary_tail,wire_product,segment,if_pos l,through,wire_entry]
  rw [wrapped _ _ _ _ _ _ (fun r => wire_idle _ _ _) (lt_of_not_ge l),ordinary_tail,
    Bridge.product,wire_product,wire_product,← rep_mul (wire_rotation x),
    ← _root_.mul_inv_rev,segment,if_neg l,through,through,wire_entry]

end Aux
end Charge

#print axioms Charge.Aux.wire_idle
#print axioms Charge.Aux.wire_out
#print axioms Charge.Aux.wire_entry
#print axioms Charge.Aux.ordinary_tail
#print axioms Charge.Aux.wire_read

end YMCS.Torus.WilsonLoop.Time
