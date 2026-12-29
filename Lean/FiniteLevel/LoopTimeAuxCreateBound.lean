import LoopTimeAuxGate
/-!
# The charged fermion source is a contraction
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
open scoped MatrixOrder Matrix.Norms.L2Operator
open YMCS.StripPrice.Cut (frame Frame)
open WilsonSlice (Mat)
variable {I : Type} [Fintype I] [DecidableEq I] {A P S : Mat I} {c : ℝ}

namespace Aux

open Plane YMCS.TimeCycle
open scoped Kronecker
variable {n : ℕ}

lemma gram_difference (A B : Mat I) (a : (Aᴴ*A)ᴴ*(Aᴴ*A) = Aᴴ*A)
    (b : Bᴴ*B = B) (h : Bᴴ*A = B) (k : A*B=B) (m : Bᴴ=B) :
    ‖A-B‖ ≤ 1 := by
  have u := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_conjTranspose,m] at u
  have y : Aᴴ * A * B = B := by rw [Matrix.mul_assoc,k,u]
  have z := congrArg Matrix.conjTranspose y
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,m] at z
  apply gram_bound
  have d : (A-B)ᴴ * (A-B) = Aᴴ*A-B := by
    rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,h,b,u,
      sub_self,sub_zero]
  rw [d,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,a,b,
    m,conjTranspose_mul,conjTranspose_conjTranspose,y,z,sub_self,sub_zero]

lemma shear_delta {x y : I} (h : x ≠ y) :
    ‖exterior (1+Matrix.single x y 1) - exterior (1:Mat I)‖ ≤ 1 := by
  rw [shear_expansion]
  apply gram_difference
  · rw [← ext_adj,← ext_mul,shear_gram h (by simp),← ext_adj,← ext_mul]
    simp [Matrix.sub_mul,Matrix.mul_sub,conjTranspose_single]
  · rw [← ext_adj,← ext_mul,erase_adj,erase_sq h]
  · rw [← ext_adj,← ext_mul,erase_adj,Matrix.mul_add,erase_sq h,erase_drop h,add_zero]
  · rw [← ext_mul,Matrix.add_mul,erase_sq h]
    have u : Matrix.single x y (1:ℂ) * erasePair x y = 0 := by
      simp [erasePair,Matrix.mul_sub,Matrix.single_mul_single_of_ne _ _ _ _ h.symm]
    rw [u,add_zero]
  rw [← ext_adj,erase_adj]

lemma src_bound (i : X I) : ‖srcOp (ket i)‖ ≤ 1 := by
  have q : upShear (ket i) = (1:Mat (Extra I)) + Matrix.single (.inl i) (.inr ()) 1 := by
    ext (a|a) (b|b) <;> simp [upShear,Matrix.single,Matrix.one_apply,ket]
  change ‖exterior (upShear (ket i)) - 1‖ ≤ 1
  rw [q,← ext_unit (I:=Extra I)]
  exact shear_delta (by simp)

lemma create_bound (p : Bool) (x : Base N) (c : Color) : ‖create p x c‖ ≤ 1 :=
  src_bound (component p x c)

end Aux
end Charge

#print axioms Charge.Aux.gram_difference
#print axioms Charge.Aux.shear_delta
#print axioms Charge.Aux.src_bound
#print axioms Charge.Aux.create_bound

end YMCS.Torus.WilsonLoop.Time
