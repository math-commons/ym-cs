import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A comparison of two complex integrals after a shared scalar has been
removed. The hypotheses use unnormalised L¹ errors, so no pointwise
divisions are needed on the complement of a cap. -/
set_option autoImplicit false
open MeasureTheory Real
namespace YMCS.Depth

noncomputable section
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y}
variable {W W' : X → ℂ} {U U' : Y → ℂ} {z : ℂ} {a b K x : ℝ}

def MassBound (μ : Measure X) (W : X → ℂ) (K : ℝ) : Prop :=
  Integrable W μ ∧ (∫ u, W u ∂μ) ≠ 0 ∧
    (∫ u, ‖W u‖ ∂μ) ≤ K * ‖∫ u, W u ∂μ‖

def Relative (μ : Measure X) (W W' : X → ℂ) (z : ℂ) (a : ℝ) : Prop :=
  Integrable W' μ ∧
    (∫ u, ‖z * W' u - W u‖ ∂μ) ≤ a * (∫ u, ‖W u‖ ∂μ)

def bill (μ : Measure X) (ν : Measure Y) (W : X → ℂ) (U : Y → ℂ) : ℝ :=
  2 * log ‖∫ u, W u ∂μ‖ - log ‖∫ v, U v ∂ν‖

lemma Relative.of_pointwise (i : Integrable W μ) (j : Integrable W' μ)
    (h : ∀ u, ‖z*W' u - W u‖ ≤ a*‖W u‖) : Relative μ W W' z a := by
  refine ⟨j,?_⟩
  have v := integral_mono ((j.const_mul z).sub i).norm (i.norm.const_mul a) h
  rwa [integral_const_mul] at v

lemma Relative.price (q : MassBound μ W K) (h : Relative μ W W' z a) (p : 0 ≤ a) :
    ‖z * (∫ u, W' u ∂μ) - (∫ u, W u ∂μ)‖ ≤ (K*a)*‖∫ u, W u ∂μ‖ := by
  rw [← integral_const_mul,← integral_sub (h.1.const_mul z) q.1,mul_comm K,mul_assoc]
  exact (norm_integral_le_integral_norm _).trans
    (h.2.trans (mul_le_mul_of_nonneg_left q.2.2 p))

lemma log_rise {u v : ℂ} (h : u ≠ 0) (j : v ≠ 0)
    (e : ‖v-u‖ ≤ a*‖u‖) : log ‖v‖ - log ‖u‖ ≤ a := by
  have p := norm_pos_iff.mpr h
  have r := norm_pos_iff.mpr j
  rw [← log_div r.ne' p.ne']
  apply (log_le_sub_one_of_pos (div_pos r p)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ p,add_mul,one_mul]
  exact sub_le_iff_le_add.mp ((norm_sub_norm_le v u).trans e)

lemma log_change {u v : ℂ} (h : u ≠ 0) (e : ‖v-u‖ ≤ a*‖u‖)
    (s : a ≤ 1/2) : |log ‖v‖ - log ‖u‖| ≤ 2*a := by
  have p := norm_pos_iff.mpr h
  have a0 : 0 ≤ a := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans e) p
  have f : ‖u‖ ≤ 2*‖v‖ := by
    have l := norm_sub_norm_le u v
    rw [norm_sub_rev] at l
    linarith only [l,e,mul_le_mul_of_nonneg_right s p.le]
  have r : v ≠ 0 := norm_pos_iff.mp (by linarith only [p,f])
  refine abs_sub_le_iff.mpr ⟨(log_rise h r e).trans (by linarith),log_rise r h ?_⟩
  rw [norm_sub_rev,mul_comm 2,mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left f a0)

lemma Relative.log_change (q : MassBound μ W K) (h : Relative μ W W' z a)
    (hz : z ≠ 0) (p : 0 ≤ a) (s : K*a ≤ 1/2) :
    |log ‖z‖ + log ‖∫ u, W' u ∂μ‖ - log ‖∫ u, W u ∂μ‖| ≤ 2*(K*a) := by
  have e := h.price q p
  have t := norm_sub_norm_le (∫ u, W u ∂μ) (z * ∫ u, W' u ∂μ)
  rw [norm_sub_rev] at t
  have u := norm_pos_iff.mpr q.2.1
  have v : 0 < ‖z * ∫ u, W' u ∂μ‖ := by
    linarith only [t,e,u,mul_le_mul_of_nonneg_right s u.le]
  have j := YMCS.Depth.log_change q.2.1 e s
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr hz)
    (norm_ne_zero_iff.mpr (right_ne_zero_of_mul (norm_pos_iff.mp v)))] at j
  exact j

/-- Both normalisations cancel since the time double uses z². -/
theorem compare_caps (mz : MassBound μ W K) (nz : MassBound ν U K)
    (d : Relative μ W W' z a) (e : Relative ν U U' (z^2) b)
    (hz : z ≠ 0) (p : 0 ≤ a) (q : 0 ≤ b) (i : K*a ≤ 1/2) (j : K*b ≤ 1/2) :
    |bill μ ν W' U' - bill μ ν W U| ≤ 2*K*(2*a+b) := by
  have v := abs_le.mp (d.log_change mz hz p i)
  have w := abs_le.mp (e.log_change nz (pow_ne_zero _ hz) q j)
  rw [norm_pow,Real.log_pow,Nat.cast_ofNat] at w
  rw [bill,bill,abs_le]
  constructor <;> linarith only [v,w]

/-- One-sided comparison with no smallness threshold. Reverse the
normalisation and the direction of comparison on the time double. -/
theorem rise_caps (mz : MassBound μ W K) (nz : MassBound ν U' K)
    (d : Relative μ W W' z a) (e : Relative ν U' U (z^2)⁻¹ b)
    (hz : z ≠ 0) (p : 0 ≤ a) (q : 0 ≤ b)
    (u : (∫ w, W' w ∂μ) ≠ 0) (v : (∫ w, U w ∂ν) ≠ 0) :
    bill μ ν W' U' - bill μ ν W U ≤ K*(2*a+b) := by
  have r := log_rise mz.2.1 (mul_ne_zero hz u) (d.price mz p)
  have h := inv_ne_zero (pow_ne_zero 2 hz)
  have s := log_rise nz.2.1 (mul_ne_zero h v) (e.price nz q)
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr hz) (norm_ne_zero_iff.mpr u)] at r
  rw [norm_mul,log_mul (norm_ne_zero_iff.mpr h) (norm_ne_zero_iff.mpr v),
    norm_inv,log_inv,norm_pow,Real.log_pow,Nat.cast_ofNat] at s
  rw [bill,bill]
  linarith only [r,s]

end
end YMCS.Depth
