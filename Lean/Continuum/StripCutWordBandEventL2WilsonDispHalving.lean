import StripCutWordBandEventL2WilsonDispProfile
/-! A dyadic majorant for the smooth trace test needs only probabilities of ordinary concentric caps. -/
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
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]

lemma exp_eight : exp (-8) ≤ 1/16 := by
  have q : (4:ℝ) ≤ exp 4 := by linarith only [Real.add_one_le_exp 4]
  have u : (16:ℝ) ≤ exp 8 := by
    rw [show (8:ℝ) = 4+4 by norm_num,Real.exp_add]
    linarith only [pow_le_pow_left₀ (by norm_num) q 2]
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by norm_num) u

lemma profile_half (n : ℕ) (A : SU) :
    profile n A ≤ (cap n 256).indicator (1 : SU → ℝ) A + (1/16)*profile (n/2) A := by
  by_cases p : A ∈ cap n 256
  · rw [Set.indicator_of_mem p,Pi.one_apply]
    exact (profile_le n A).trans (le_add_of_nonneg_right (by unfold profile; positivity))
  rw [Set.indicator_of_notMem p,zero_add]
  have q := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds A))
  have h : 256 < (n:ℝ)*(1-halfTrace A) := lt_of_not_ge p
  have u : 2*((n/2:ℕ):ℝ) ≤ n := by exact_mod_cast (by omega : 2*(n/2) ≤ n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right exp_eight (show 0 ≤ profile (n/2) A from (exp_pos _).le))
  rw [profile,profile,← Real.exp_add,Real.exp_le_exp]
  linarith only [h,mul_le_mul_of_nonneg_right u q]

theorem halve (μ : Measure SU) [IsFiniteMeasure μ] (n : ℕ) :
    response μ n ≤ μ.real (cap n 256) + (1/16)*response μ (n/2) := by
  have m := cap_meas n 256
  have y : Integrable ((cap n 256).indicator (1 : SU → ℝ)) μ := (integrable_const _).indicator m
  have v := (profile_int μ (n/2)).const_mul (1/16:ℝ)
  have u := integral_mono (profile_int μ n) (y.add v) (profile_half n)
  simp only [Pi.add_apply] at u
  rw [integral_add y v,integral_indicator_one m,integral_const_mul] at u
  exact u

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
