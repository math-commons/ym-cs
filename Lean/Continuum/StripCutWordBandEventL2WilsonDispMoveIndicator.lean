import StripCutWordBandEventL2WilsonDispMoveFixed
/-! Explicit comparison between a test on the rescaled deficit and a single Borel event. -/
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
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

variable {μ : Measure SU} [IsProbabilityMeasure μ]

lemma profile_upper (n : ℕ) (B : ℝ) :
    response μ n ≤ μ.real (cap n B) + exp (-(B/16)) := by
  let S := cap n B
  have b : Integrable (S.indicator (1 : SU → ℝ)) μ :=
    (integrable_const (1:ℝ)).indicator (cap_meas _ _)
  have q : ∀ A : SU, profile n A ≤ S.indicator (1 : SU → ℝ) A + exp (-(B/16)) := by
    intro A
    by_cases l : A ∈ S
    · rw [Set.indicator_of_mem l]
      exact (profile_le n A).trans (le_add_of_nonneg_right (exp_pos _).le)
    rw [Set.indicator_of_notMem l,zero_add]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
      (le_of_lt (lt_of_not_ge l)) (by norm_num)))
  have e := integral_mono (profile_int μ n) (b.add (integrable_const _)) q
  simp only [Pi.add_apply] at e
  rw [integral_add b (integrable_const _)] at e
  have y : (∫ A, S.indicator (1 : SU → ℝ) A ∂μ) = μ.real S := integral_indicator_one (cap_meas n B)
  rw [y,
    integral_const,probReal_univ,one_smul] at e
  exact e

lemma profile_lower (n : ℕ) (B : ℝ) :
    exp (-(B/16)) * μ.real (cap n B) ≤ response μ n := by
  rw [← integral_indicator_one (cap_meas n B),← integral_const_mul]
  apply integral_mono (((integrable_const (1:ℝ)).indicator
    (cap_meas n B)).const_mul _) (profile_int μ n)
  intro A
  by_cases q : A ∈ cap n B
  · simp only [Set.indicator_of_mem q,mul_one]
    exact Real.exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right q (by norm_num)))
  simp only [Set.indicator_of_notMem q,mul_zero]
  exact (exp_pos _).le

lemma profile_cap {n : ℕ} (p : 0 < c) (h : 16*c^2 ≤ response μ n) :
    8*c^2 ≤ μ.real (cap n (-16*Real.log (8*c^2))) := by
  have x := profile_upper (μ:=μ) n (-16*Real.log (8*c^2))
  rw [show -(-16*Real.log (8*c^2)/16) = Real.log (8*c^2) by ring,Real.exp_log
    (by positivity)] at x
  linarith only [x,h]

end Spatial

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
