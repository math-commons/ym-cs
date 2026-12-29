import StripCutWordBandEventL2WilsonDispLimit
/-! At the chosen cutoff, retain the strip parameters in a predicate on probability laws. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ} {ζ₀ : ProbabilityMeasure SU}

def Candidate (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i a t : ℕ) (ζ₀ : ProbabilityMeasure SU) :=
  ∃ x o d, ticksAt α R (Z i) (ψ t) ≤ d ∧ d ≤ 2*ticksAt α R (Z i) (ψ t) ∧
    (ζ₀ : Measure SU) = stripLaw g k α R (L (φ a)) (ψ t) x o d

theorem witness (w : Scales α R g L ψ φ) (p : 0 < c) (h : Hit g k α R L P Q Z ψ φ i c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ μ : ProbabilityMeasure SU,
      Candidate g k α R L Z ψ φ i a t μ ∧
      16*c^2 ≤ response (μ : Measure SU) (perimeterSize α R P Q i (ψ t)) := by
  filter_upwards [forced w p h] with a y
  filter_upwards [y] with t e
  obtain ⟨x,o,d,l,r,q⟩ := e
  let μ := spatialLaw g k α R (L (φ a)) 0 (ψ t)
  letI : IsProbabilityMeasure μ := law_probability (w.beta t) k _ _ _ _
  have j := Measure.isProbabilityMeasure_map (μ:=μ) (strip_cont x o d).measurable.aemeasurable
  exact ⟨⟨_,j⟩,⟨x,o,d,l,r,rfl⟩,q⟩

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
