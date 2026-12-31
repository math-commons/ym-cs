import Conditioned
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-!
# Normalization of the Gaussian density used by the compact construction
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset Metric
open scoped Classical RealInnerProductSpace ENNReal
namespace YMCS.Conditioned
open Triple
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def raw (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  (volume : Measure V).withDensity fun x => ENNReal.ofReal (g x)

theorem integrable_heat {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : E => Real.exp (-b * ‖x‖ ^ 2)) := by
  have t := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b:=(b:ℂ)) hb 0 (0:E)
  simpa only [zero_mul,add_zero,Complex.norm_exp,Complex.neg_re,Complex.mul_re,
    Complex.ofReal_re,Complex.neg_im,Complex.ofReal_im,neg_zero,sub_zero,
    ← Complex.ofReal_pow] using t.norm

theorem integrable_g : Integrable (g : E → ℝ) := by
  convert integrable_heat (E:=E) (show (0:ℝ) < 1/2 by norm_num) using 1
  funext x
  unfold g
  congr 1
  ring

instance finite_raw : IsFiniteMeasure (raw E) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal integrable_g
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

theorem char_raw (t : E) :
    charFun (raw E) t =
      ((Real.pi:ℂ) / (1/2)) ^ (Module.finrank ℝ E / 2 : ℂ) * Complex.exp (-‖t‖^2 / 2) := by
  rw [charFun_apply,raw,integral_withDensity_eq_integral_toReal_smul
    density_measurable (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have a := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (b:=(1/2:ℂ)) (by norm_num) Complex.I t
  rw [Complex.I_sq] at a
  rw [show -(1:ℂ) * ‖t‖^2 / (4 * (1/2)) = -‖t‖^2 / 2 by ring] at a
  refine Eq.trans (integral_congr_ae ?_) a
  filter_upwards with x
  rw [g,ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,
    Complex.ofReal_exp,← Complex.exp_add,real_inner_comm]
  push_cast
  congr 1
  ring

theorem raw_std :
    raw E = (raw E Set.univ) • stdGaussian E := by
  letI : IsFiniteMeasure ((raw E Set.univ) • stdGaussian E) :=
    ⟨by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _)⟩
  apply Measure.ext_of_charFun
  funext t
  have h := char_raw (0:E)
  rw [charFun_zero,norm_zero,Complex.ofReal_zero,zero_pow (by decide : 2 ≠ 0),
    neg_zero,zero_div,Complex.exp_zero,mul_one] at h
  rw [char_raw,← h,charFun_apply,integral_smul_measure,
    ← charFun_apply,charFun_stdGaussian,Complex.real_smul]
  rfl

#print axioms integrable_heat
#print axioms char_raw
#print axioms raw_std
end YMCS.Conditioned
end
