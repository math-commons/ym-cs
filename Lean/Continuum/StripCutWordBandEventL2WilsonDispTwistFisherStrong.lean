import StripCutWordBandEventL2WilsonDispTwistFisherSignal
/-! A fixed cost along the rail forces a single link to carry at least an inverse square fraction. -/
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

theorem Signal.large (y : Signal μ d n u C V) (h : Model β F L μ)
    (s : Simple p d) (c : Measurable L) (t : mobile p d L) :
    u/4 ≤ cost (liftWeight β F) (bend p V d) := by
  have b : Measurable (fun U => profile n (L U)) := (profile_cont n).measurable.comp c
  have e := contrast h.ok (preserve_bend s V) b (fun _ => (exp_pos _).le)
    (fun _ => profile_le _ _)
  unfold mobile at t
  have a := y.baseline
  rw [h.mean] at a
  simp only [one_mul] at a
  simp only [t] at e
  rw [← h.mean n (V^d)] at e
  have q : 0 ≤ movedMean μ n (V^d)⁻¹ :=
    integral_nonneg fun _ => (exp_pos _).le
  have z : 0 ≤ movedMean μ n (V^d) :=
    integral_nonneg fun _ => (exp_pos _).le
  linarith only [y.quiet,q,z,e,a]

theorem Signal.link (y : Signal μ d n u C V) (h : Model β F L μ)
    (s : Simple p d) (c : Measurable L) (t : mobile p d L) (z : 0 < u) :
    ∃ i < d, u/4 ≤ (d:ℝ)^2 * cost (liftWeight β F) (stepTurn p V i) :=
  pick_link h.ok s (by positivity) (y.large h s c t)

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
