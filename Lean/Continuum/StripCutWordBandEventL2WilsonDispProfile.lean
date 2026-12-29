import StripCutWordBandEventL2WilsonDispCubic
/-! Use an exponential function of the Wilson trace as a smooth test at angular scale one over the square root of the perimeter. -/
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

def profile (n : ℕ) (A : SU) := exp (-((n:ℝ)*(1-halfTrace A)/16))

lemma profile_cont (n : ℕ) : Continuous (profile n) := by
  unfold profile
  exact Real.continuous_exp.comp
    ((continuous_const.mul (continuous_const.sub continuous_half)).div_const 16).neg

lemma profile_le (n : ℕ) (A : SU) : profile n A ≤ 1 := by
  have u := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds A))
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

def response (μ : Measure SU) (n : ℕ) := ∫ A, profile n A ∂μ

lemma profile_int (μ : Measure SU) [IsFiniteMeasure μ] (n : ℕ) : Integrable (profile n) μ :=
  integrable_test ⟨_,profile_cont n⟩

lemma response_nn (μ : Measure SU) (n : ℕ) : 0 ≤ response μ n :=
  integral_nonneg fun _ => (exp_pos _).le

lemma response_le (μ : Measure SU) [IsProbabilityMeasure μ] (n : ℕ) : response μ n ≤ 1 := by
  have v := integral_mono (profile_int μ n) (integrable_const (1:ℝ)) (profile_le n)
  simpa only [response,integral_const,probReal_univ,one_smul] using v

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
