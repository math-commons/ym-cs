import StripCutWordOSActual
/-! Injectivity of positive-time evolution follows from symmetry at dyadic half-times and strong continuity at zero. -/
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

lemma halve (s : ℝ≥0) (f : Space A) (e : T s f = 0) : T (s/2) f = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [T_symmetric,← T_add,add_halves,e,inner_zero_right]

lemma T_zero_only (s : ℝ≥0) (f : Space A) (e : T s f = 0) : f = 0 := by
  have u (n : ℕ) : T (s*(1/2)^n) f = 0 := by
    induction n with
    | zero => simpa using e
    | succ n h =>
      rw [pow_succ,← mul_assoc,mul_one_div]
      exact halve _ _ h
  have j := (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (1/2:ℝ≥0) < 1)).const_mul s
  rw [mul_zero] at j
  have h := ((strong f).tendsto 0).comp j
  rw [T_zero] at h
  exact tendsto_nhds_unique h (by simp only [Function.comp_def,u]; exact tendsto_const_nhds)

theorem T_injective (A : Law) (s : ℝ≥0) : Function.Injective (T (A := A) s) := by
  intro f g h
  exact sub_eq_zero.mp (T_zero_only s _ (by rw [map_sub,h,sub_self]))

end Reconstruct

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
