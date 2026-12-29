import StripCutWordBandEventL2Truncate
/-! Testing the density against its own bounded pieces gives the square-integrability estimate without a lower bound on the variance. -/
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

def information (ρ : Measure X) (w : X → ℝ) := ∫ x, w x ^ 2 ∂ρ

lemma information_nn (ρ : Measure X) (w : X → ℝ) : 0 ≤ information ρ w :=
  integral_nonneg fun _ => sq_nonneg _

variable [IsProbabilityMeasure ρ]

lemma Controls.piece (e : Controls ρ w c) (p : 0 ≤ c)
    (a : Integrable w ρ) (h : Measurable w) (z : (∫ x, w x ∂ρ) = 0) (n : ℕ) :
    (∫ x in window w n, w x ^ 2 ∂ρ) ≤ c := by
  let S := window w n
  have b := (covering ρ h).measurableSet n
  have q := e.bounded a z (h.indicator b) (by positivity) (window_bound w n)
  have l : (fun x => S.indicator w x * w x) = S.indicator (fun x => w x ^ 2) := by
    funext x
    by_cases r : x ∈ S <;> simp [r,sq]
  have y : (fun x => (S.indicator w x)^2) = S.indicator (fun x => w x ^ 2) := by
    funext x
    by_cases r : x ∈ S <;> simp [r]
  rw [score,spread,l,y,integral_indicator b] at q
  have t := q.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (sq_nonneg _)) p)
  by_contra! r
  rw [sq] at t
  exact (mul_lt_mul_of_pos_left r (p.trans_lt r)).not_ge t

theorem Controls.square (e : Controls ρ w c) (p : 0 ≤ c)
    (a : Integrable w ρ) (h : Measurable w) (z : (∫ x, w x ∂ρ) = 0) :
    Integrable (fun x => w x ^ 2) ρ ∧ information ρ w ≤ c := by
  have q := covering ρ h
  have b := Eventually.of_forall (f := atTop) (e.piece p a h z)
  have u := q.integrable_of_integral_bounded_of_nonneg_ae c
    (truncated_int a h) (.of_forall fun _ => sq_nonneg _) b
  exact ⟨u,le_of_tendsto (q.integral_tendsto_of_countably_generated u) b⟩

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
