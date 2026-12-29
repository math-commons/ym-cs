import ResolvedRoots
/-!
# Polynomial damping away from the finitely many roots of a test
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Resolved

open YMCS.Torus YMCS.Torus.Vacuum MeasureTheory Filter Real
open scoped Topology
variable {N : Shape}

open Polynomial
variable {f : Field N → ℝ} {d : Field N → ℂ} {P Q : ℂ[X]} {C₀ : ℝ}


def factor (P : ℂ[X]) (c : ℝ) := P.map (starRingEnd ℂ) * C (↑c:ℂ)⁻¹
def damp (P : ℂ[X]) (c : ℝ) := 1 - P * factor P c

theorem damping (f : Field N → ℝ) (P : ℂ[X]) (c : ℝ) (U : Field N) :
    value f (damp P c) U = ((1 - ‖value f P U‖^2 / c : ℝ) : ℂ) := by
  have a := conjugate f P U
  unfold value at a ⊢
  simp only [damp,factor,eval_sub,eval_one,eval_mul,eval_C,a,← mul_assoc,
    Complex.mul_conj',Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_inv,
    Complex.ofReal_mul,Complex.ofReal_pow,div_eq_mul_inv]

variable (b : 0 < C₀) (w : ∀ U, ‖value f P U‖^2 < C₀)
include b w

theorem bound (n : ℕ) (U : Field N) :
    ‖value f (damp P C₀ ^ n) U‖ ≤ 1 := by
  have h : 0 ≤ 1 - ‖value f P U‖^2 / C₀ := sub_nonneg.mpr ((div_lt_one b).mpr (w U)).le
  rw [show value f (damp P C₀ ^ n) U = (value f (damp P C₀) U)^n from eval_pow _,
    norm_pow,damping,Complex.norm_real,Real.norm_of_nonneg h]
  exact pow_le_one₀ h (sub_le_self _ (by positivity))

theorem fade {U : Field N} (p : value f P U ≠ 0) :
    Tendsto (fun n : ℕ => value f (damp P C₀ ^ n) U) atTop (𝓝 0) := by
  have h : 0 ≤ 1 - ‖value f P U‖^2 / C₀ := sub_nonneg.mpr ((div_lt_one b).mpr (w U)).le
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one h (sub_lt_self _ (by positivity))
  have x (n : ℕ) : value f (damp P C₀ ^ n) U = (value f (damp P C₀) U)^n := eval_pow _
  simp_rw [x,damping]
  simpa only [Function.comp_def,Complex.ofReal_zero,Complex.ofReal_pow] using
    (Complex.continuous_ofReal.tendsto _).comp t

#print axioms damping
#print axioms bound
#print axioms fade

end YMCS.Resolved
