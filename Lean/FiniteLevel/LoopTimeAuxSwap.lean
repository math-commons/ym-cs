import LoopTimeAuxCentre
/-!
# Covariance of the one-particle spatial transfer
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

variable {A B C D W : Mat I} (u : Wᴴ*W=1) (v : W*Wᴴ=1)
  (h : A*W=W*B) (r : C*W=W*D) (a : IsUnit A) (b : IsUnit B)

include h a b in
lemma swap_inv : A⁻¹ * W = W * B⁻¹ := by
  calc
    A⁻¹ * W = A⁻¹ * (W * B) * B⁻¹ := by
      rw [Matrix.mul_assoc, B.mul_nonsing_inv_cancel_right W (b.map detMonoidHom)]
    _ = W * B⁻¹ := by rw [← h,A.nonsing_inv_mul_cancel_left W (a.map detMonoidHom)]

include h u in
lemma swap_det : A.det = B.det := by
  have x := congrArg Matrix.det h
  rw [det_mul,det_mul,mul_comm W.det] at x
  exact mul_right_cancel₀ (IsUnit.ne_zero (show IsUnit W.det from
    .of_mul_eq_one (Wᴴ.det) (by rw [mul_comm,← det_mul,u,det_one]))) x

include h r a b u v in
lemma swap_free : SliceWeight.free (WilsonSlice.top C) (WilsonSlice.bottom I) A *
    WilsonSlice.rotation Wᴴ = WilsonSlice.rotation Wᴴ *
      SliceWeight.free (WilsonSlice.top D) (WilsonSlice.bottom I) B := by
  have i := swap_inv h a b
  have d := adj_swap u v r
  simp only [WilsonSlice.transfer,WilsonSlice.rotation,conjTranspose_conjTranspose,
    fromBlocks_multiply,Matrix.mul_zero,Matrix.zero_mul,zero_add,add_zero,neg_zero,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc]
  simp only [r,← Matrix.mul_assoc,i,d,h]

end Aux
end Charge

#print axioms Charge.Aux.swap_inv
#print axioms Charge.Aux.swap_det
#print axioms Charge.Aux.swap_free

end YMCS.Torus.WilsonLoop.Time
