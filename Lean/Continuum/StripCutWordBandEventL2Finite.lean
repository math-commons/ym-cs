import StripCutWordBandEventL2Spatial
/-! The one-slice response density is square integrable for the original signed regulator. Its squared norm is bounded by the one-step energy at twice the delay. -/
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

theorem finite (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) :
    let ρ := baseLaw β k A B m s r
    let ν := change β k u m s r
    Valid ρ ν ∧ value ρ ν ≤ energy s (advanced β k u m s (2*r)) := by
  intro ρ ν
  letI pr : IsProbabilityMeasure ρ := law_probability p k _ _ _ _
  have e := SignedMeasure.withDensityᵥ_rnDeriv_eq ν ρ (dominated p k u m r z)
  have a := SignedMeasure.integrable_rnDeriv ν ρ
  have y := congrArg (fun q : SignedMeasure (SliceSpace A B) => q Set.univ) e
  rw [withDensityᵥ_apply a MeasurableSet.univ,setIntegral_univ] at y
  have l := y.trans (mass_zero p k u _ _ z)
  have b : Controls ρ (ν.rnDeriv ρ) (energy s (advanced β k u m s (2*r))) := by
    intro f
    have j := centered p k u (single A B f) m r z
    rw [reads p k u _ m r z,var_eq p] at j
    exact j
  have nn := (sq_nonneg _).trans (advanced_compare p k u m (2*r) z).2.2.1
  have q := b.square nn a (SignedMeasure.measurable_rnDeriv _ _) l
  exact ⟨⟨pr,e,l,q.1⟩,q.2⟩

theorem limit_iff (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) (h : 0 ≤ c) :
    value (baseLaw β k A B m s r) (change β k u m s r) ≤ c ↔
    ∀ v : Word A B 0, slopeAt β k u (m+2*r*s) s r v ^ 2 ≤
      variance β k (v 0) m (2*(2*r)*s+(4*s-1)) * c := by
  rw [← (finite p k u m r z).1.iff h]
  constructor
  · intro a v
    rw [reads p k u v m r z,var_eq p]
    exact a (v 0)
  intro a f
  have q := a (single A B f)
  rw [reads p k u _ m r z,var_eq p] at q
  exact q

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
