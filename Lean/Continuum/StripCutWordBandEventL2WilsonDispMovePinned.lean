import StripCutWordBandEventL2WilsonDispMoveBase
/-! At each physical cutoff one common base suffices in every cap estimate and in the definition of admissible cluster laws. -/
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
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

theorem window_origin (w : Scales α R g L ψ φ) (k : ℤ) (i a t : ℕ) (C : ℝ) :
    Window g k α R L P Q Z ψ φ i a t C ↔
    ∀ o d, ticksAt α R (Z i) (ψ t) ≤ d → d ≤ 2*ticksAt α R (Z i) (ψ t) →
      CapBound (stripLaw g k α R (L (φ a)) (ψ t) (0,0) o d)
        (perimeterSize α R P Q i (ψ t)) C := by
  refine ⟨fun h => h (0,0),?_⟩
  intro h x o d l r
  have e := h o d l r
  rw [same_base w k a t (0,0) x o d] at e
  exact e

theorem candidate_origin (w : Scales α R g L ψ φ) (k : ℤ) (i a t : ℕ) (μ : ProbabilityMeasure SU) :
    Candidate g k α R L Z ψ φ i a t μ ↔
    ∃ o d, ticksAt α R (Z i) (ψ t) ≤ d ∧ d ≤ 2*ticksAt α R (Z i) (ψ t) ∧
      (μ : Measure SU) = stripLaw g k α R (L (φ a)) (ψ t) (0,0) o d := by
  constructor
  · rintro ⟨x,o,d,l,r,u⟩
    exact ⟨o,d,l,r,u.trans (same_base w k a t x _ o d)⟩
  rintro ⟨o,d,l,r,u⟩
  exact ⟨(0,0),o,d,l,r,u⟩

end Spatial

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
