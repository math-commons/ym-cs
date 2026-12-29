import StripCutWordBandEventL2WilsonRates
/-! The gap bounds every scalar moment table on each detoured path. Only the first trace moment is required for the one-sided slope cap. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def TraceCaps (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ s F d,
    pathTable g k α R L P Q Z ψ φ i r a t s F d ≤ (exp (-m)^(2*r)+ε)^2

def PathCaps (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ s,
    pathSlope g k α R L P Q Z ψ φ i r a t s ≤ (exp (-m)^(2*r)+ε)/2

theorem gap_trace (w : Scales α R g L ψ φ)
    (b : Tests g k (ribbon α R L P Q Z) ψ φ A) (p : 0 < m₀) (h : Gap A m₀) :
    TraceCaps g k α R L P Q Z ψ φ m₀ := by
  intro i r ε q
  filter_upwards [(b.gap m₀ p).mp h i r ε q,sandwich w k P Q Z i r] with a y z
  filter_upwards [y,z] with t e u
  exact fun s F d => ((u s).2 F d).trans e

theorem trace_path (w : Scales α R g L ψ φ)
    (h : TraceCaps g k α R L P Q Z ψ φ m₀) :
    PathCaps g k α R L P Q Z ψ φ m₀ := by
  intro i r ε q
  filter_upwards [h i r ε q,sandwich w k P Q Z i r] with a y z
  filter_upwards [y,z] with t e u
  intro s
  have v := (u s).1.trans (e s _ _)
  have j := le_of_sq_le_sq (a := 2*pathSlope g k α R L P Q Z ψ φ i r a t s)
    (b := exp (-m₀)^(2*r)+ε) (by linarith only [v]) (by positivity)
  linarith only [j]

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
