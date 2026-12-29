import StripCutWordOSWeighted
/-! Doubling removes all presentation-dependent constants, extending the same exponential rate to every vector. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Words
open Mixed
namespace Reconstruct
open MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical InnerProductSpace NNReal
variable {A : Law}
variable {m : ℝ} {V : Mixed.Table}

lemma weight_double (f : Space A) (s : ℝ≥0) :
    (weight m f s)^2 ≤ weight m f 0 * weight m f (s+s) := by
  have r : ‖T s f‖^2 ≤ ‖f‖ * ‖T (s+s) f‖ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),T_symmetric,← T_add]
    exact re_inner_le_norm _ _
  simp only [weight,NNReal.coe_zero,zero_mul,exp_zero,one_mul,T_zero,NNReal.coe_add]
  rw [mul_pow,pow_two,← exp_add,add_mul,mul_left_comm ‖f‖]
  exact mul_le_mul_of_nonneg_left r (exp_pos _).le

lemma weighted_decay (f : Space A) (e : ∃ C, ∀ s, weight m f s ≤ C) (s : ℝ≥0) :
    ‖T s f‖ ≤ exp (-(s:ℝ)*m) * ‖f‖ := by
  rw [← weight_iff]
  have h := doubling (weight m f) (fun _ => mul_nonneg (exp_pos _).le (norm_nonneg _))
    e (weight_double f) s
  simpa only [weight,NNReal.coe_zero,zero_mul,exp_zero,one_mul,T_zero] using h

def Gap (A : Law) (m : ℝ) : Prop :=
  ∀ (s : ℝ≥0) (f : Space A), ‖T s (center f)‖ ≤ exp (-(s:ℝ)*m) * ‖center f‖

theorem gap_of_spectral (q : Spectral A.data (2*m)) : Gap A m := by
  intro s f
  induction f using UniformSpace.Completion.induction_on with
  | hp =>
    have c : Continuous (center (A := A)) := continuous_id.sub P.continuous
    exact isClosed_le ((T _).continuous.comp c).norm (continuous_const.mul c.norm)
  | ih f => exact weighted_decay _ (weight_bounded q f) s

theorem gap_iff_ker : Gap A m ↔
    ∀ (s : ℝ≥0) (f : Space A), P f = 0 → ‖T s f‖ ≤ exp (-(s:ℝ)*m) * ‖f‖ := by
  refine ⟨fun h s f e => ?_,fun h s f => h s _ (P_center f)⟩
  simpa only [center,e,sub_zero] using h s f

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
