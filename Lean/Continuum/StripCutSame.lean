import StripCutMonotone
import StripCutSample
/-! The same finite circumference can be used at both separations. The extra occupied time steps are retained before the fixed-volume limit. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

variable {T : Tower α w g k R x y} {U : Tests α R x y} {P : ℕ → MatrixEntries}
    {Q : MatrixEntries} {M₁ M₂ : ℕ → ℕ}

lemma duration_add (α : ℕ → ℝ) (R : ℝ) (i m n : ℕ) :
    duration α R i (m+(n+1)) = duration α R i m + duration α R i n := by
  simp only [duration,Nat.cast_add]
  ring

lemma gap_limit (d : PairLimits g k U φ X Q)
    (p : 0 < b) (h : 2*b < t)
    (v : Tendsto (fun i => duration α R (φ i) (M₁ i)) atTop (𝓝 (t-2*b)))
    (l : Tendsto (fun i => duration α R (φ i) (M₂ i)) atTop (𝓝 b)) (μ : ℝ) :
    Tendsto (fun i => twoGap (beta g (α (φ i))) k (U (φ i)) (M₁ i) (M₂ i)) atTop
      (𝓝 ((∑' j, pairTerms Q X μ 0 t b j) - (∑' j, pairTerms Q X μ 0 t (2*b) j))) := by
  have q := d t b μ p (by linarith) (fun i => M₁ i + (M₂ i + 1)) M₂ (by
    simp only [duration_add]
    rw [show t-b = t-2*b+b by ring]
    exact v.add l) l
  have u := d t (2*b) μ (by positivity) h M₁ (fun i => M₂ i + (M₂ i + 1)) v (by
    simp only [duration_add]
    rw [two_mul]
    exact l.add l)
  exact (Complex.continuous_re.continuousAt.tendsto.comp q).sub
    (Complex.continuous_re.continuousAt.tendsto.comp u)

theorem PairLimits.same_lower (d : PairLimits g k U φ X Q)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (z : StrictMono φ) (a : 0 < b) (h : 2*b < t) (μ : ℝ)
    (w : ∀ᶠ i in atTop, δ ≤ twoGap (beta g (α i)) k (U i)
      (ticksAt α R (t-2*b) i - 1) (ticksAt α R b i - 1)) :
    δ ≤ (∑' j, pairTerms Q X μ 0 t b j) - (∑' j, pairTerms Q X μ 0 t (2*b) j) :=
  ge_of_tendsto (gap_limit d a h (arc p e r z (sub_pos.mpr h)) (arc p e r z a) μ)
    (z.tendsto_atTop.eventually w)

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
