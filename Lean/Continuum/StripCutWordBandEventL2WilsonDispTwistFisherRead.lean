import StripCutWordBandEventL2WilsonDispTwistFisherLaw
/-! Integrating the likelihood after lifting it back to the full Haar field. -/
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

variable {A B l : ℕ} {q : SliceSpace A B → Y} {r : Y → ℝ}

def liftWeight (β : ℝ) (F : Field N → ℝ) (U : Field N) :=
  Conditional.weight β U * F U

theorem read (g : 0 ≤ β) (hq : Measurable q)
    (h : Conditional.Comparison (Conditional.marginal β 0 m l q) (Conditional.marginal β k m l q) r)
    (z : ∀ y, 0 ≤ r y) {f : Y → ℝ} (b : Measurable f) :
    (∫ y, f y ∂Conditional.marginal β k m l q) =
    ∫ U, f (Conditional.readout m l q U) * liftWeight β (r ∘ Conditional.readout m l q) U
      ∂prior (Conditional.box A B m l) := by
  letI := law_probability g k A B m l
  letI := law_probability g 0 A B m l
  haveI : IsFiniteMeasure (Conditional.marginal β k m l q) := by unfold Conditional.marginal; infer_instance
  haveI : IsFiniteMeasure (Conditional.marginal β 0 m l q) := by unfold Conditional.marginal; infer_instance
  rw [integrate h z f,Conditional.reference g m l hq,integral_map (readout_meas m l hq).aemeasurable
    (show Measurable (fun y => r y * f y) from h.meas.mul b).aestronglyMeasurable]
  have t := pure_integral β MeasurableSet.univ (fun U => r (Conditional.readout m l q U) * f (Conditional.readout m l q U))
  simp only [setIntegral_univ] at t
  refine t.trans (integral_congr_ae (.of_forall fun U => ?_))
  simp only [liftWeight,comp_apply]
  ring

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
