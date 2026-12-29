import StripCutWordBandEventProbability
/-! Each response on a measurable spatial event is controlled by its Bernoulli variance in the true one-point marginal. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

lemma flag_sq {S : Set X} (h : MeasurableSet S) :
    (flag S h).mul (flag S h) = flag S h := by
  unfold Mask.mul flag
  congr 1
  funext x
  by_cases q : x ∈ S <;> simp [q]

theorem bernoulli (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) {S : Set (SliceSpace A B)} (h : MeasurableSet S) :
    let ν := responseMeasure β k u (m+2*r*s) s r
    let μ := law β k A B m (2*(2*r)*s+(4*s-1))
    ν S ^ 2 ≤ μ.real S * (1-μ.real S) * energy s (advanced β k u m s (2*r)) := by
  dsimp only
  rw [← (response_represents p k u (m+2*r*s) s r).event S h,law_event p k _ _ h]
  have e := centered p k u (single A B (flag S h)) m r z
  simp only [variance,single,flag_sq] at e
  rw [show ∀ x : ℝ, x*(1-x)=x-x^2 by intro x; ring]
  exact e

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
