import StripCutWordBandEventL2WilsonDispTwistCondForced
import StripCutWordBandEventL2WilsonDispTwistCondCost
/-! Quantitative comparison on every Borel observation of one slice. -/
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

variable {S : Set Y} {u H : ℝ}

theorem detect (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (hq : Measurable q)
    (e : Rare (marginal β 0 m n q) (marginal β k m n q) S u H) :
    H * u^3 ≤ haarCost * bill β k (readout m n q) S ∧
    ∃ r, Comparison (marginal β 0 m n q) (marginal β k m n q) r ∧
      ratioAt β k (readout m n q) = r ∘ readout m n q ∧
      u/2 ≤ (marginal β k m n q).real (S ∩ high r (cutoff u H)) := by
  refine ⟨e.cost (bill_nn _ _ _ _) (measured p k m n hq e.meas),?_⟩
  obtain ⟨r,d,t⟩ := density_exists p k m n hq
  letI := law_probability p 0 A B m n
  letI : IsFiniteMeasure (marginal β 0 m n q) := by unfold marginal; infer_instance
  exact ⟨r,d,t,e.tail_mass d⟩

theorem push_rare {μ ν : Measure Y} {f : Y → X} {T : Set X}
    (m : Measurable f) (s : MeasurableSet T) (h : Rare μ ν (f ⁻¹' T) u H) :
    Rare (μ.map f) (ν.map f) T u H := by
  refine ⟨s,h.amplitude,h.scale,?_,?_⟩
  · rw [Measure.real,Measure.map_apply m s]
    exact h.mass
  · rw [Measure.real,Measure.map_apply m s]
    exact h.small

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
