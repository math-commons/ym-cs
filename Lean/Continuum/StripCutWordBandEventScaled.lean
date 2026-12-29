import StripCutWordBandEventCentered
import StripCutWordBandEventTVResult
/-! Keep the actual one-point variance of each adaptive witness in the physical double limit. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

def sliceVar (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (r t : ℕ)
    (v : Match α R l 0 t) :=
  let s := ticksAt α R 1 t
  variance (Torus.beta g (α t)) k (v 0) (reserve α R (l-2*0-4) (2*(2*r)) t)
    (2*(2*r)*s+(4*s-1))

lemma range_sliceVar (w : Scales α R g L ψ φ) (k : ℤ) (l : ℝ) (r t : ℕ)
    (v : Match α R l 0 (ψ t)) :
    0 ≤ sliceVar g k α R l r (ψ t) v ∧ sliceVar g k α R l r (ψ t) v ≤ 1/4 :=
  variance_bounds (w.beta t) k _ _ _

theorem scaled (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ v,
      mixedSpeed g k V (fun _ => 0) ψ φ i r a t v ^ 2 ≤
        sliceVar g k α R (L (φ a)) r (ψ t) v *
        readout g k V (fun _ => 0) ψ φ i (2*r) energy a t := by
  filter_upwards [w.room 0 (2*(2*r))] with x y
  filter_upwards [y] with j e
  intro v
  dsimp only [mixedSpeed,readout]
  rw [reserve_add _ _ _ _ _ e]
  exact centered (w.beta j) k _ _ _ _ (positive_ticks _ _ _ _)

theorem first_variance (w : Scales α R g L ψ φ) (k : ℤ) (V : Slices α R L)
    (i r a t : ℕ) :
    readout g k V (fun _ => 0) ψ φ i (2*r) energy a t ≤
      2*sliceVar g k α R (L (φ a)) r (ψ t) (V i (φ a) (ψ t)) :=
  (energy_variance (w.beta t) k _ _ _ (positive_ticks _ _ _ _)).1

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
