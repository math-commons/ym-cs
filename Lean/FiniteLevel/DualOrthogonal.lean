import DualDefect
/-!
# An exact mixed Gram identity and a lower bound on the averaged forward error
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

lemma paired_identity (a : Cap (1/30) U) :
    (dirac U * basis N)ᴴ * output U = (base N)ᴴ * base N := by
  rw [output,response,dual,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (dirac U)ᴴ,← conjTranspose_mul,Matrix.nonsing_inv_mul _ (cap_unit a),
    conjTranspose_one,Matrix.one_mul,← Matrix.mul_assoc,← conjTranspose_mul]
  rfl

lemma reverse_identity (a : Cap (1/30) U) :
    (output U)ᴴ * (dirac U * basis N) = (base N)ᴴ * base N := by
  rw [← conjTranspose_conjTranspose (dirac U * basis N),← conjTranspose_mul,
    paired_identity a,conjTranspose_mul,conjTranspose_conjTranspose]

lemma pair_balance (a : Cap (1/30) U) (j : State N) :
    weight (output U) j - weight (base N) j + (weight (dirac U * basis N) j - weight (base N) j)
      = weight (output U - dirac U * basis N) j := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_add,Complex.ofReal_sub,← gram_entry]
  rw [conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,paired_identity a,
    reverse_identity a,Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply]
  abel

lemma negative_row {W K B : ℝ} {f : Fin 4 → ℂ} (h : Control K B f)
    (b : 0 ≤ B) (k : 0 ≤ K) (w : 1 ≤ W) (z : ℂ) (u : ‖z‖ ≤ W) :
    ∑ p, (‖z‖^2 - ‖f p + z‖^2) ≤ tariff K * B * W := by
  refine le_trans (sum_le_sum ?_) (h.neg.row b k w z u)
  intro p _
  simp only [Complex.sq_norm,Complex.normSq_add,Complex.normSq_neg,neg_mul,Complex.neg_re]
  linarith [Complex.normSq_nonneg (f p)]

end LocalDet

#print axioms LocalDet.paired_identity
#print axioms LocalDet.reverse_identity
#print axioms LocalDet.pair_balance
#print axioms LocalDet.negative_row

end FiveBox
end YMCS.Marked.FiniteLevel
