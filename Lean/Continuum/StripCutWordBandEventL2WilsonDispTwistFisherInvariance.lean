import StripCutWordBandEventL2WilsonDispTwistBlockImpact
/-! Haar invariance for arbitrary measurable tests on the bent links. -/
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


variable {p : ℕ → Site N × Axis} {a : Axis}

lemma preserve {T : Field N → Field N} (c : Continuous T)
    (h : ∀ f : Field N → ℝ, Continuous f → (∫ U, f (T U) ∂prior N) = ∫ U, f U ∂prior N) :
    MeasurePreserving T (prior N) (prior N) := by
  refine ⟨c.measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  rw [integral_map c.measurable.aemeasurable f.continuous.aestronglyMeasurable]
  exact h f f.continuous

lemma preserve_bend (h : Simple p d) (V : SU) :
    MeasurePreserving (bend p V d) (prior N) (prior N) :=
  preserve (bend_cont _ _ _) (bend_integral h V)

def stepTurn (p : ℕ → Site N × Axis) (V : SU) (j : ℕ) :=
  pivot (p j) (turn p V j)

lemma preserve_step (h : Simple p (j+1)) (V : SU) :
    MeasurePreserving (stepTurn p V j) (prior N) (prior N) :=
  preserve (pivot_cont _ (turn_cont _ _ _)) (pivot_integral _ (turn_cont _ _ _) (turn_free h V))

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
