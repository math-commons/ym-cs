import StripCutWordBandEventL2Gauge
import StripCutWordBandEventL2Criterion
/-! Finite gauge-invariant histograms can be chosen separately at every mesh and volume. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

abbrev spatialShape (α : ℕ → ℝ) (R l : ℝ) (t : ℕ) :=
  dim 1 (ticksAt α R l t) (ticksAt α R l t)

def bins (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ) (c : ℝ) :=
  GaugeBins (spatialShape α R (L (φ a)) (ψ t))
    (spatialLaw g k α R (L (φ a)) r (ψ t)) (atScale g k V ψ φ i r a t) c

def Large (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∃ n,
    ∃ proj : Links (spatialShape α R (L (φ a)) (ψ t)) → Fin (n+2),
    Measurable proj ∧ Invariant (spatialShape α R (L (φ a)) (ψ t)) proj ∧
      c < histogram (spatialLaw g k α R (L (φ a)) 0 (ψ t))
        (atScale g k V ψ φ i 0 a t) proj

def Small (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (m : ℝ) :=
  ∀ i r, ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    bins g k V ψ φ i r a t ((exp (-m)^(2*r)+ε)^2)

lemma bin_limit (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ c : ℝ, 0 ≤ c →
      (bins g k V ψ φ i r a t c ↔ powerAt g k V ψ φ i r a t ≤ c) := by
  filter_upwards [w.room 0 (2*(2*r))] with a y
  filter_upwards [y] with j e
  intro c h
  dsimp only [bins,powerAt,atScale]
  rw [reserve_add _ _ _ _ _ e]
  exact gauge (w.beta j) k _ _ _ (positive_ticks _ _ _ _) h

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
