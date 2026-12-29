import StripCutWordBandEventL2WilsonPair
import StripCutWordBandEventL2WilsonJoined
/-! Nontriviality forces a positive fraction of equal-time pairs to have a positive covariance, with a fixed lower threshold. This gives a one-slice obstruction independent of a time decay ansatz. -/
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

def Correlated (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∀ᶠ a in atTop, ∀ᶠ t in atTop, c ≤ fraction (pairAt g k α R L P Q Z ψ φ i a t) c

theorem pair_signal (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Hit g k α R L P Q Z ψ φ i c) :
    Correlated g k α R L P Q Z ψ φ i (2*c^2) := by
  filter_upwards [h,pair_bound w k P Q Z i 0] with a x y
  filter_upwards [x,y] with t b e
  obtain ⟨s,q⟩ := b
  have m := e s
  norm_num at m
  let f := pairAt g k α R L P Q Z ψ φ i a t
  letI : IsProbabilityMeasure (spatialLaw g k α R (L (φ a)) 0 (ψ t)) :=
    law_probability (w.beta t) k _ _ _ _
  have z : ∀ j, f j ≤ 1 := fun _ => covariance_le _ _
  have u : 4*c^2 ≤ mean f :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le q 2) (by norm_num : (0:ℝ) ≤ 4)).trans m
  rw [show 2*c^2 = 4*c^2/2 by ring]
  exact frequent (by positivity) z u

theorem required (w : Scales α R g L ψ φ)
    (b : Detection g k α R L P Q Z ψ φ A) (e : Excited A) :
    ∃ i c, 0 < c ∧ Correlated g k α R L P Q Z ψ φ i c := by
  obtain ⟨i,c,p,h⟩ := b.mass.mp e
  exact ⟨i,2*c^2,by positivity,pair_signal w p (often_hit p h)⟩

theorem vanishing (w : Scales α R g L ψ φ)
    (b : Detection g k α R L P Q Z ψ φ A)
    (h : ∀ i, ∀ c > 0, ∃ᶠ a in atTop, ∃ᶠ t in atTop,
      fraction (pairAt g k α R L P Q Z ψ φ i a t) c < c) : ¬ Excited A := by
  intro e
  obtain ⟨i,c,p,d⟩ := required w b e
  obtain ⟨a,y,z⟩ := ((h i c p).and_eventually d).exists
  obtain ⟨t,q,u⟩ := (y.and_eventually z).exists
  exact q.not_ge u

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
