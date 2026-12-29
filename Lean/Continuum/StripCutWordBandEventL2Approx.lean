import StripCutWordBandEventL2Quantize
/-! Pointwise approximation of masks passes to both the signed response and the actual variance. No moment bound beyond integrability of the density is needed. -/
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

variable {F : ℕ → Mask X} {f : Mask X}

lemma score_limit (a : Integrable w ρ) (t : ∀ x, Tendsto (fun n => (F n).f x) atTop (𝓝 (f.f x))) :
    Tendsto (fun n => score ρ w (F n).f) atTop (𝓝 (score ρ w f.f)) := by
  refine tendsto_integral_of_dominated_convergence (fun x => ‖w x‖)
    (fun n => ((F n).meas.aestronglyMeasurable.mul a.aestronglyMeasurable))
    a.norm (fun n => .of_forall fun x => ?_) (.of_forall fun x => (t x).mul_const (w x))
  rw [norm_mul,Real.norm_of_nonneg ((F n).pos _)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((F n).hi _)

lemma mean_limit [IsProbabilityMeasure ρ]
    (t : ∀ x, Tendsto (fun n => (F n).f x) atTop (𝓝 (f.f x))) :
    Tendsto (fun n => ∫ x, (F n).f x ∂ρ) atTop (𝓝 (∫ x, f.f x ∂ρ)) := by
  simpa only [score,mul_one] using score_limit (integrable_const (μ:=ρ) (1:ℝ)) t

lemma spread_limit [IsProbabilityMeasure ρ]
    (t : ∀ x, Tendsto (fun n => (F n).f x) atTop (𝓝 (f.f x))) :
    Tendsto (fun n => spread ρ (F n).f) atTop (𝓝 (spread ρ f.f)) := by
  have h := mean_limit (ρ:=ρ) (F:=fun n => (F n).mul (F n)) (f:=f.mul f)
    fun x => (t x).mul (t x)
  unfold spread
  simp only [sq]
  exact h.sub ((mean_limit t).mul (mean_limit t))

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
