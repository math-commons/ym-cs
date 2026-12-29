import StripCutWordBandEventL2WilsonDispTwistFisherContrast
import StripCutWordBandEventL2WilsonDispTwistFisherRail
/-! One common rotation controls the response of every positive lift. -/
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
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {p : ℕ → Site N × Axis} {a : Axis} {V : SU}
variable {F H : Field N → ℝ} {L : Field N → SU} {μ : Measure SU}
variable {T S : Field N → Field N} {u : ℝ}

structure Signal (μ : Measure SU) (d n : ℕ) (u C : ℝ) (V : SU) : Prop where
  baseline : u ≤ movedMean μ n 1
  quiet : movedMean μ n (V^d)⁻¹ + movedMean μ n (V^d) ≤ u/8
  small : (n:ℝ)*(d:ℝ)^2*(1-halfTrace V) ≤ C

theorem detect (b : 0 < u) :
    ∃ C > 0, ∃ t : ℝ, ∀ (n : ℕ), t ≤ √(n:ℝ) → ∀ μ : Measure SU,
      IsProbabilityMeasure μ → u ≤ movedMean μ n 1 → ∀ j : ℕ, ∃ V, Signal μ (2^j) n u C V := by
  obtain ⟨C,a,t,r⟩ := quiet (show 0 < u/8 by positivity)
  refine ⟨2*C,by positivity,t,?_⟩
  intro n e μ h z j
  obtain ⟨Q,v,w,l⟩ := r n e μ h
  obtain ⟨V,f,q⟩ := tiny_root v j a w
  exact ⟨V,z,by rw [f]; exact l,q⟩

lemma rotated (h : Model β F L μ) (s : Simple p d) (c : Measurable L) (t : mobile p d L)
    (n : ℕ) (V : SU) :
    (∫ U, profile n (L U) * liftWeight β F (bend p V d U) ∂prior N) =
    movedMean μ n (V^d)⁻¹ := by
  rw [h.mean]
  have b : Measurable (fun U => profile n ((V^d)⁻¹ * L U) * liftWeight β F U) :=
    ((profile_cont n).measurable.comp (measurable_const.mul c)).mul h.ok.meas
  rw [← change (preserve_bend s V) b]
  unfold mobile at t
  simp only [t,inv_mul_cancel_left]

end Fisher

end Twist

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
