import StripCutWordBandEventL2WilsonDispTwistFisherFall
/-! The unrotated test is recovered away from the likelihood loss event. -/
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
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {p : ℕ → Site N × Axis} {a : Axis} {V : SU}
variable {F H : Field N → ℝ} {L : Field N → SU} {μ : Measure SU}
variable {T S : Field N → Field N} {u : ℝ}

lemma pointwise (h : Model β F L μ) (s : Straight p d a) (g : 0 ≤ β)
    (q : Block.priceAt β d V ≤ 1/2) (n : ℕ) (U : Field N) :
    profile n (L U) * liftWeight β F U ≤ (lossSet F p d V).indicator (liftWeight β F) U +
      4 * (profile n (L U)*liftWeight β F (bend p V d U) +
           profile n (L U)*liftWeight β F (bend p V⁻¹ d U)) := by
  have b : 0 ≤ profile n (L U) := (exp_pos _).le
  by_cases a : U ∈ lossSet F p d V
  · rw [Set.indicator_of_mem a]
    refine (mul_le_of_le_one_left (h.ok.nn U) (profile_le n _)).trans (le_add_of_nonneg_right ?_)
    exact mul_nonneg (by norm_num) (add_nonneg (mul_nonneg b (h.ok.nn _)) (mul_nonneg b (h.ok.nn _)))
  rw [Set.indicator_of_notMem a]
  linarith only [mul_le_mul_of_nonneg_left (recovery h s g q U a) b]

def lost (β : ℝ) (F : Field N → ℝ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) :=
  ∫ U in lossSet F p d V, liftWeight β F U ∂prior N

end Fisher

end Twist

end Dispersion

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
