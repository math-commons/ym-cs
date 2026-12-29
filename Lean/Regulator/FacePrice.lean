import RealIncrement
import CompactPaths
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

open scoped Matrix.Norms.L2Operator

lemma product_charge (a b : SU) :
    defect (a*b) ≤ 2*(defect a + defect b) := by
  have e := op.triangle (a*b) b 1
  rw [show op.d (a*b) b = op.d a 1 by simpa using op.right b a 1] at e
  have k (g : SU) : (op.d g 1)^2 = 2 * defect g := wilson_norm g
  have m : 0 ≤ op.d (a*b) 1 := norm_nonneg _
  nlinarith only [k a,k b,k (a*b),sq_nonneg (op.d a 1 - op.d b 1),
    pow_le_pow_left₀ m e 2]

lemma inverse_charge (a : SU) : defect a⁻¹ = defect a := by
  rw [defect,defect,inv_adjugate,trace_fin_two,trace_fin_two,adjugate_fin_two]
  simp [add_comm]

theorem face_price (U : Field M) (x : Site M) (i j : Axis) :
    defect (face U x i j) ≤ 4*(defect (U (x,i)) + defect (U (Torus.step x i,j)) +
      defect (U (Torus.step x j,i)) + defect (U (x,j))) := by
  rw [face,mul_assoc (_*_)]
  refine (product_charge _ _).trans ?_
  have k := product_charge (U (Torus.step x j,i))⁻¹ (U (x,j))⁻¹
  rw [inverse_charge,inverse_charge] at k
  linarith only [k,product_charge (U (x,i)) (U (Torus.step x i,j))]

theorem move_charge (x : Colour.Triple) : defect (Colour.move x) ≤ ‖x‖^2 / 2 := by
  have a : ((Colour.move x).val 0 0).re = Real.cos ‖x‖ :=
    congrArg Prod.fst (Angular.angular x)
  rw [defect,trace_fin_two,(quaternion (Colour.move x)).1,Complex.add_re,Complex.conj_re,a]
  have e := Real.cos_two_mul (‖x‖/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  have b := pow_le_pow_left₀ (abs_nonneg _) (show |Real.sin (‖x‖/2)| ≤ |‖x‖/2| from Real.abs_sin_le_abs) 2
  rw [sq_abs,sq_abs] at b
  nlinarith only [e,b,Real.sin_sq_add_cos_sq (‖x‖/2)]

end
end YMCS.Torus.Vacuum.Comparison
