import StripCutWordBandLateCurve
/-! A sufficient regulator estimate for the interacting model, expressed entirely with three signed traces at microscopic separations. -/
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

def MicroBounds (g : ℝ) (k : ℤ) (U : ListWords α R L D) (H : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (δ C : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop,
    let s := ticksAt α R 1 (ψ t)
    let F := short (Torus.beta g (α (ψ t))) k (U i (φ a) (ψ t))
      (ticksAt α R (L (φ a)-2*H i-4) (ψ t)-1) s
    δ ≤ localSlope s F ∧ localSquare s F ≤ C

theorem Survey.signal_of_micro (v : Survey g k U H₀ ψ φ A ι)
    (w : Scales α R g L ψ φ) (u : 0 ≤ δ) (c : 0 < K) (y : C ≤ K*δ/4)
    (b : MicroBounds g k U H₀ ψ φ i δ C) :
    retained δ K ≤ lateCurve A (ι i) := by
  refine (v.lateCurve_limit i).lower ?_
  filter_upwards [b] with x z
  filter_upwards [z,w.fine K] with t d h
  exact three (w.beta t) u c h (positive_ticks _ _ _ _) d.1 (d.2.trans y)

theorem Survey.norm_of_micro (v : Survey g k U H₀ ψ φ A ι)
    (w : Scales α R g L ψ φ) (u : 0 ≤ δ) (c : 0 < K) (y : C ≤ K*δ/4)
    (b : MicroBounds g k U H₀ ψ φ i δ C) :
    16*retained δ K ≤ ‖center (origin A (ι i))‖^2 :=
  (mul_le_mul_of_nonneg_left (v.signal_of_micro w u c y b)
    (by norm_num)).trans (sharp_lateCurve A _)

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
