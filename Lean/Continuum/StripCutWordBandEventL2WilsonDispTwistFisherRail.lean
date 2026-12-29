import StripCutWordBandEventL2WilsonDispTwistFisherChain
/-! Cauchy bound for a rail of individually Haar-preserving link pivots. -/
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

theorem rail_cost (h : DensityOK H) (z : Simple p d) (V : SU) :
    cost H (bend p V d) ≤ (d:ℝ) * ∑ i ∈ range d, cost H (stepTurn p V i) := by
  induction d with
  | zero => simp [cost,shift,bend]
  | succ d ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have b := z.cut (show d ≤ d+1 by omega)
    by_cases e : d = 0
    · subst d
      simp [bend,stepTurn]
    have a := chain h (preserve_bend b V) (preserve_step z V) d
    rw [bend]
    unfold stepTurn at *
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
    linarith only [a,mul_le_mul_of_nonneg_left (ih b) (by positivity : 0 ≤ (d:ℝ)+1)]

theorem pick_link (h : DensityOK H) (z : Simple p d) {v : ℝ} (b : 0 < v)
    (e : v ≤ cost H (bend p V d)) :
    ∃ i < d, v ≤ (d:ℝ)^2 * cost H (stepTurn p V i) := by
  have t := e.trans (rail_cost h z V)
  by_cases r : d = 0
  · simp [r] at t
    exact (b.not_ge t).elim
  by_contra! q
  have f := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr r)
    (fun i a => q i (mem_range.mp a))
  rw [← mul_sum,sum_const,card_range,nsmul_eq_mul] at f
  linarith only [f,mul_le_mul_of_nonneg_left t (Nat.cast_nonneg (α:=ℝ) d)]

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
