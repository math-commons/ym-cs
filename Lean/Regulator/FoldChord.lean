import FifthMoment
import AngularInverse
import InnerAngularBall
import FacePrice
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.Vacuum.Forest.Fold
open Slice Comparison YMCS.LatticePaths YMCS.Torus.Vacuum.Germ Prediction
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Ward YMCS.Ward.Path YMCS.Ward.Link
open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost
open YMCS.Degrees YMCS.SeriesGradient
open Slice.Continuation
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε t b ρ L : ℝ}
variable {x y : Site M} {g : Frames M} {μ C : ℝ}

theorem angle_chord (z : Angular.R) (h : ‖WithLp.toLp 2 z‖ ≤ Real.pi) (i : Axis) :
    |z i| ≤ 2 * op.d (Angular.put z) 1 := by
  let x : Colour.Triple := WithLp.toLp 2 z
  have q : |z i| ≤ ‖x‖ := (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le x i)
  have a : ((Colour.move x).val 0 0).re = Real.cos ‖x‖ :=
    congrArg Prod.fst (Angular.angular x)
  have e := Real.cos_two_mul (‖x‖/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  have w : (op.d (Colour.move x) 1)^2 = 2*defect (Colour.move x) := wilson_norm _
  rw [defect,trace_fin_two,(quaternion (Colour.move x)).1,Complex.add_re,Complex.conj_re,a] at w
  have u : 2 * Real.sin (‖x‖/2) ≤ op.d (Colour.move x) 1 := by
    refine le_of_sq_le_sq ?_ (show 0 ≤ op.d (Colour.move x) 1 from norm_nonneg _)
    nlinarith only [w,e,Real.sin_sq_add_cos_sq (‖x‖/2)]
  have b := Real.mul_le_sin (div_nonneg (norm_nonneg x) zero_le_two) (div_le_div_of_nonneg_right h (by norm_num))
  have y : (1:ℝ)/2 ≤ 2/Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  change |z i| ≤ 2 * op.d (Colour.move x) 1
  linarith only [q,u,b,mul_le_mul_of_nonneg_right y (div_nonneg (norm_nonneg x) zero_le_two)]

def LogRoom (r : ℝ) :=
  ∀ U : SU, op.d U 1 < r → Angular.put (Angular.angle U) = U ∧
    ∀ i, |Angular.angle U i| ≤ 2*op.d U 1

lemma log_room : ∃ r, 0 < r ∧ LogRoom r := by
  have t : Tendsto (fun U => WithLp.toLp 2 (Angular.angle U)) (𝓝 1) (𝓝 0) := by
    simpa only [Function.comp_def,WithLp.toLp_zero] using
      (PiLp.continuous_toLp 2 _).continuousAt.tendsto.comp Angular.angle_near
  have m := t.norm.eventually (gt_mem_nhds
    (show ‖(0:Colour.Triple)‖ < Real.pi by simpa using Real.pi_pos))
  obtain ⟨r,z,p⟩ := Metric.eventually_nhds_iff.mp (Angular.angle_put.and m)
  refine ⟨r,z,fun U u => ?_⟩
  rw [deq] at u
  obtain ⟨e,h⟩ := p u
  refine ⟨e,fun i => ?_⟩
  simpa only [e] using angle_chord _ h.le i

end
end YMCS.Torus.Vacuum.Forest.Fold
