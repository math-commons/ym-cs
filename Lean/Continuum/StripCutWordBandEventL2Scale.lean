import StripCutWordBandEventL2Finite
import StripCutWordBandEventRelativeTests
/-! Apply the density inequality on the already selected physical boxes, keeping the same time, volume and mesh indices. -/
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

def spatialLaw (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (r t : ℕ) :=
  baseLaw (Torus.beta g (α t)) k (ticksAt α R l t) (ticksAt α R l t)
    (reserve α R (l-2*0-4) (2*(2*r)) t) (ticksAt α R 1 t) r

def powerAt (g : ℝ) (k : ℤ) (V : Slices α R L) (ψ φ : ℕ → ℕ) (i r a t : ℕ) :=
  value (spatialLaw g k α R (L (φ a)) r (ψ t)) (atScale g k V ψ φ i r a t)

theorem live (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      Valid (spatialLaw g k α R (L (φ a)) r (ψ t)) (atScale g k V ψ φ i r a t) ∧
      powerAt g k V ψ φ i r a t ≤ readout g k V (fun _ => 0) ψ φ i (2*r) energy a t ∧
      ∀ c : ℝ, 0 ≤ c → (powerAt g k V ψ φ i r a t ≤ c ↔
        ∀ v, mixedSpeed g k V (fun _ => 0) ψ φ i r a t v ^ 2 ≤
          sliceVar g k α R (L (φ a)) r (ψ t) v * c) := by
  filter_upwards [w.room 0 (2*(2*r))] with a y
  filter_upwards [y] with j e
  dsimp only [powerAt,atScale,readout,mixedSpeed]
  rw [reserve_add _ _ _ _ _ e]
  have z := positive_ticks α R 1 (ψ j)
  have l := finite (w.beta j) k (V i (φ a) (ψ j))
    (reserve α R (L (φ a)-2*0-4) (2*(2*r)) (ψ j)) r z
  exact ⟨l.1,l.2,fun _ h => limit_iff (w.beta j) k _ _ _ z h⟩

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
