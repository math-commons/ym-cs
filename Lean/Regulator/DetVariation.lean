import KernelInverse
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Matrix Finset Filter
open scoped Matrix.Norms.Operator Classical
noncomputable section
namespace YMCS.TraceSeries
variable {I : Type*} [Fintype I] [DecidableEq I]

open Polynomial in
lemma at_identity (B : Matrix I I ℂ) :
    HasDerivAt (fun z : ℂ => (1 + z • B).det) B.trace 0 := by
  have h := Polynomial.hasDerivAt (1 + (X : ℂ[X]) • B.map C).det 0
  rw [Matrix.derivative_det_one_add_X_smul] at h
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)
  change _ = (evalRingHom z) _
  rw [RingHom.map_det]
  apply congrArg Matrix.det
  ext i j
  by_cases e : i = j <;> simp [Matrix.map_apply,e] <;> ring

theorem determinant (A : Matrix I I ℂ) (z : ℂ) (B : Matrix I I ℂ)
    (h : (1 - z • A) * B = A) :
    HasDerivAt (fun w : ℂ => (1 - w • A).det) ((1 - z • A).det * -B.trace) z := by
  have b := at_identity (-B)
  rw [Matrix.trace_neg] at b
  have shift : HasDerivAt (fun w : ℂ => w-z) 1 z := (hasDerivAt_id' z).sub_const z
  rw [← sub_self z] at b
  have c := (b.comp (h := fun w : ℂ => w-z) z shift).const_mul (1 - z • A).det
  rw [mul_one] at c
  refine c.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  change (1 - w • A).det = (1 - z • A).det * (1 + (w-z) • -B).det
  rw [← det_mul,mul_add,mul_one,mul_smul_comm,mul_neg,h,sub_smul,smul_neg,smul_neg]
  congr 1
  abel

end YMCS.TraceSeries
end
