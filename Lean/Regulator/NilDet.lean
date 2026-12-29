import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Complex.Basic
open Matrix Finset Polynomial
open scoped Classical
namespace YMCS.WilsonPath
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

lemma nil_det {N : Matrix I I ℂ} (h : IsNilpotent N) :
    (1 - N).det = 1 := by
  have a := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h
  have b := sub_eq_zero.mp (isNilpotent_iff_eq_zero.mp a)
  have c := N.eval_charpoly 1
  simpa [b] using c.symm

lemma nil_det_plus {N : Matrix I I ℂ} (h : IsNilpotent N) :
    (1 + N).det = 1 := by simpa using nil_det h.neg
end
end YMCS.WilsonPath
