import StripCutWordBandEventL2Supremum
/-! Recover single-slice moments and the corresponding signed response by integration against their exact measures. -/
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

lemma on_slice (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (f : SliceTest A B) :
    marked β k f m n = ∫ x, f.f x ∂law β k A B m n := by
  letI := law_probability p k A B m n
  have e := ref_represents p k A B m n
  apply mean_eq e _ f
  intro S h
  rw [law_event p k _ _ h,e.event]

lemma var_eq (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (f : SliceTest A B) :
    variance β k f m n = spread (law β k A B m n) f.f := by
  rw [variance,on_slice p,on_slice p,spread]
  simp only [Mask.mul,sq]

abbrev baseLaw (β : ℝ) (k : ℤ) (A B m s r : ℕ) :=
  law β k A B m (2*(2*r)*s+(4*s-1))

abbrev change (β : ℝ) (k : ℤ) (u : Word A B 0) (m s r : ℕ) :=
  responseMeasure β k u (m+2*r*s) s r

lemma reads (p : 0 ≤ β) (k : ℤ) (u v : Word A B 0)
    (m r : ℕ) (z : 0 < s) :
    let ρ := baseLaw β k A B m s r
    let ν := change β k u m s r
    slopeAt β k u (m+2*r*s) s r v = score ρ (ν.rnDeriv ρ) (v 0).f := by
  intro ρ ν
  letI : IsProbabilityMeasure ρ := law_probability p k _ _ _ _
  have e := SignedMeasure.withDensityᵥ_rnDeriv_eq ν ρ (dominated p k u m r z)
  have y := score_eq (response_represents p k u (m+2*r*s) s r)
    (SignedMeasure.integrable_rnDeriv _ _) e (v 0)
  rwa [single_word] at y

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
