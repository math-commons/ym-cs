import StripCutWordBandEventL2WilsonDispTwistFisherRead
/-! A positive full-field representative with all rotated means fixed by the slice projection. -/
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

structure Model (β : ℝ) (F : Field N → ℝ) (L : Field N → SU) (μ : Measure SU) : Prop where
  meas : Measurable F
  nn : ∀ U, 0 ≤ F U
  total : (∫ U, liftWeight β F U ∂prior N) = 1
  mean : ∀ (n : ℕ) (Q : SU), movedMean μ n Q =
    ∫ U, profile n (Q * L U) * liftWeight β F U ∂prior N

theorem model (g : 0 ≤ β) (hq : Measurable q)
    (h : Conditional.Comparison (Conditional.marginal β 0 m l q) (Conditional.marginal β k m l q) r)
    (z : ∀ y, 0 ≤ r y) {f : Y → SU} (b : Measurable f) :
    Model β (r ∘ Conditional.readout m l q) (f ∘ Conditional.readout m l q)
      ((law β k A B m l).map (f ∘ q)) := by
  letI := law_probability g k A B m l
  refine ⟨h.meas.comp (readout_meas _ _ hq),fun _ => z _,?_,?_⟩
  · haveI : IsProbabilityMeasure (Conditional.marginal β k m l q) :=
      Measure.isProbabilityMeasure_map hq.aemeasurable
    have e := read g hq h z (measurable_const (a:=(1:ℝ)))
    simpa using e.symm
  intro n Q
  have w : Measurable (fun G : SU => profile n (Q * G)) :=
    ((profile_cont n).comp (continuous_const.mul continuous_id)).measurable
  rw [movedMean,← Measure.map_map b hq,integral_map b.aemeasurable w.aestronglyMeasurable]
  exact read g hq h z (w.comp b)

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
