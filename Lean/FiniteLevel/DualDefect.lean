import DualBounds
/-!
# Control the squared change of the inverse-adjoint output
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

lemma column_norm (A B : Kernel N) (j : State N) :
    weight (A*B) j ≤ ‖A‖^2 * weight B j := by
  rw [← expand_col,← expand_col,← action_col]
  have u := (act A).le_opNorm (WithLp.toLp 2 (B.col j))
  rw [show ‖act A‖ = ‖A‖ from l2_opNorm_toEuclideanCLM A] at u
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) u 2

lemma weight_neg (A : Kernel N) (j : State N) : weight (-A) j = weight A j := by
  simp [weight]

lemma weight_sub (A B : Kernel N) (j : State N) :
    weight (A-B) j ≤ 2 * weight A j + 2 * weight B j := by
  unfold weight
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.sub_apply]
  have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (A i j) (B i j)) 2
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

lemma output_error (a : Cap (1/30) U) :
    output U - base N =
      -(response U * ((dirac U - dirac (1:Field N))ᴴ * base N)) := by
  rw [output,dual,conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    ← Matrix.mul_assoc _ (dirac U)ᴴ,response_cancel a,Matrix.one_mul,neg_sub]

lemma dual_change (a : Cap (1/30) U) {j : State N} {D : ℝ} (h : Envelope U j D)
    (p : Fin 4) : weight (output (rotated U p) - base N) j ≤ 2 * (adjointCost^2 * D) := by
  have r : Cap (1/30) (rotated U p) := a.rotate (fun _ => palette p)
  rw [output_error r,weight_neg]
  have q := pow_le_pow_left₀ (norm_nonneg _) (response_norm r) 2
  rw [Real.sq_sqrt (by norm_num)] at q
  exact (column_norm (response (rotated U p)) ((delta U p)ᴴ * base N) j).trans
    (mul_le_mul q (adjoint_weight h p) (show 0 ≤ weight ((delta U p)ᴴ * base N) j from
      sum_nonneg fun _ _ => sq_nonneg _) (by norm_num))

def deviation := 4*adjointCost^2 + 2*total^2

lemma pair_deviation (a : Cap (1/30) U) {j : State N} {D : ℝ} (h : Envelope U j D)
    (p : Fin 4) :
    weight (output (rotated U p) - dirac (rotated U p) * basis N) j ≤ deviation * D := by
  rw [← sub_sub_sub_cancel_right (output _) _ (base N)]
  have t : dirac (rotated U p) * basis N - base N = delta U p * basis N := by
    rw [delta,Matrix.sub_mul,base]
  rw [t]
  refine (weight_sub _ _ j).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (dual_change a h p) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left (forward_weight h p) (by norm_num : (0:ℝ) ≤ 2))).trans ?_)
  unfold deviation
  exact le_of_eq (by ring)

end LocalDet

#print axioms LocalDet.column_norm
#print axioms LocalDet.weight_neg
#print axioms LocalDet.weight_sub
#print axioms LocalDet.output_error
#print axioms LocalDet.dual_change
#print axioms LocalDet.pair_deviation

end FiveBox
end YMCS.Marked.FiniteLevel
