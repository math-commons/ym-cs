import StripCutWordBandDoubleTime
/-! The bound is simultaneous over all matching-width words, with one pair of volume and mesh thresholds. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {C₀ : ℕ → Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ}

abbrev Match (α : ℕ → ℝ) (R l : ℝ) (d t : ℕ) :=
  Word (ticksAt α R l t) (ticksAt α R l t) d

def mixedSpeed (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r a t : ℕ)
    (V : Match α R (L (φ a)) (D i (ψ t)) (ψ t)) :=
  let s := ticksAt α R 1 (ψ t)
  speed s (compareAt (Torus.beta g (α (ψ t))) k (U i (φ a) (ψ t)) V
    (reserve α R (L (φ a)-2*H i-4) (2*r) (ψ t)) s r)

lemma same_speed (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i r a t : ℕ) :
    mixedSpeed g k U H ψ φ i r a t (U i (φ a) (ψ t)) =
      readout g k U H ψ φ i r speed a t := rfl

lemma Scales.cross (w : Scales α R g L ψ φ) (k : ℤ) (U : ListWords α R L D)
    (H : ℕ → ℝ) (i r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ V,
      mixedSpeed g k U H ψ φ i r a t V ^ 2 ≤ readout g k U H ψ φ i (2*r) energy a t := by
  filter_upwards [w.room (H i) (2*(2*r))] with x y
  filter_upwards [y] with j e
  intro V
  dsimp only [mixedSpeed,readout]
  rw [reserve_add _ _ _ _ _ e]
  exact cross_bound (w.beta j) k _ _ _ _ (positive_ticks _ _ _ _)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
