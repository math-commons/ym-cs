import StripCutWordBandEventL2Gauge
/-! The full signed score is unchanged by orbital averaging, whereas the probability cost can only decrease. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

structure Reynolds (N : Shape) (ρ : Measure (Links N)) (ν : SignedMeasure (Links N)) : Prop where
  valid : Valid ρ ν
  same : ∀ f, score ρ (ν.rnDeriv ρ) (averaged N f).f = score ρ (ν.rnDeriv ρ) f.f
  less : ∀ f, spread ρ (averaged N f).f ≤ spread ρ f.f

theorem reynolds (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) :
    Reynolds (dim 1 A B) (baseLaw β k A B m s r) (change β k u m s r) := by
  let ρ := baseLaw β k A B m s r
  let ν := change β k u m s r
  refine ⟨(finite p k u m r z).1,?_,?_⟩
  · intro f
    have b (d : SliceTest A B) : slopeAt β k u (m+2*r*s) s r (single A B d) =
        score ρ (ν.rnDeriv ρ) d.f := reads p k u _ m r z
    change score ρ (ν.rnDeriv ρ) _ = score ρ (ν.rnDeriv ρ) _
    rw [← b,← b,← put,← put]
    exact slope_average p k _ _ _ _ _ _ _
  intro f
  have y := average_var p k m (2*(2*r)*s+(4*s-1)) f
  rwa [var_eq p,var_eq p] at y

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
