import PathElimination
import Mathlib.LinearAlgebra.Matrix.SchurComplement
open Matrix Finset Polynomial
open scoped Classical
namespace YMCS.WilsonPath
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {J : Type*} [Fintype J] [DecidableEq J]
    {P S A : Matrix I I ℂ} {m : ℕ}

theorem compressed (hm : 0 < m) (proj : P*P = P) (ac : P*A = A*P)
    (seam : P*S^m = S^m*P) (disjoint : ∀ r < m, r ≠ 0 → P*S^r*P = 0)
    (nil : ((1-P)*S)^m = 0)
    (E : Matrix I J ℂ) (F : Matrix J I ℂ) (p : E*F = P)
    (D : Matrix J J ℂ) (d : 1+F*(A-S^m)*E = D) :
    (1-S+P*A).det = D.det := by
  rw [open_det hm proj ac seam disjoint nil,← p,Matrix.mul_assoc,det_one_add_mul_comm,d]
end
end YMCS.WilsonPath
