import StripCutWordBandEventL2WilsonDispTwistCondMarginal
/-! The slice cost equals the squared marginal density on every visible event. -/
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
namespace Conditional
variable {k : ℤ}

variable {A B : ℕ} {q : SliceSpace A B → Y}

theorem exact_cost (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (hq : Measurable q)
    {r : Y → ℝ} (u : Measurable r) (e : ratioAt β k (readout m n q) = r ∘ readout m n q)
    {S : Set Y} (s : MeasurableSet S) :
    power (marginal β 0 m n q) r S = bill β k (readout m n q) S := by
  rw [reference p m n hq,bill,e,power,power,setIntegral_map s
    (u.pow_const 2).aestronglyMeasurable (readout_meas m n hq).aemeasurable]
  rfl

theorem measured (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (hq : Measurable q)
    {S : Set Y} (s : MeasurableSet S) :
    ((marginal β k m n q).real S)^2 ≤ (marginal β 0 m n q).real S *
      bill β k (readout m n q) S := by
  obtain ⟨r,d,e⟩ := density_exists p k m n hq
  letI := law_probability p 0 A B m n
  letI : IsFiniteMeasure (marginal β 0 m n q) := by unfold marginal; infer_instance
  rw [← exact_cost p k m n hq d.meas e s]
  exact d.square s

end Conditional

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
