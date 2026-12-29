import WeaveCover
/-!
# A bounded complex observation preserves the positive block bound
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

namespace Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.L2Operator
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]
variable [DecidableEq I] {A B C V : Mat I} {i j m n : ℕ}


omit [DecidableEq I] in
theorem paint {z : ℂ} (p : A.PosSemidef) (h : ‖z‖ ≤ 1) :
    Covers A (z • A) := by
  intro U V
  have d : 0 ≤ 1 - conj z * z := by
    rw [Complex.conj_mul',sub_nonneg,Complex.le_def,← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im]
    simpa using pow_le_one₀ (norm_nonneg _) h (n:=2)
  have b := (p.conjTranspose_mul_mul_same (U-z • V)).add
    ((p.conjTranspose_mul_mul_same V).smul d)
  rw [← sub_nonneg,nonneg_iff_posSemidef]
  have a : Aᴴ=A := p.isHermitian
  simp only [conjTranspose_sub,conjTranspose_smul,Complex.star_def,Matrix.sub_mul,
    Matrix.mul_sub,smul_mul_assoc,mul_smul_comm,sub_smul,one_smul] at b
  simp only [mul_smul_comm,smul_mul_assoc,conjTranspose_smul,conjTranspose_mul,
    conjTranspose_conjTranspose,Complex.star_def,a,Matrix.mul_assoc]
  simp only [Matrix.mul_assoc] at b
  convert b using 1
  all_goals try rfl
  rw [smul_sub,smul_smul,mul_comm z (conj z)]
  abel

#print axioms paint

end Interlace
end YMCS.Torus.WilsonLoop.Time
