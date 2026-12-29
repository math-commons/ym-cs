import StripCutWordBandEventL2WilsonDispTwistFisherSharpen
/-! Dyadic multiplication amplifies squared angular distance by at most the square of the length. -/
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


lemma twice_angle (V : SU) : 1-halfTrace (V^2) ≤ 4*(1-halfTrace V) := by
  have h := trace_pair V V
  rw [inv_mul_cancel,half_one,← sq] at h
  linarith only [h,sq_nonneg (1-halfTrace V)]

lemma angle (V : SU) (j : ℕ) :
    1-halfTrace (V^(2^j:ℕ)) ≤ ((2^j:ℕ):ℝ)^2*(1-halfTrace V) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,pow_mul]
    push_cast at *
    linarith only [ih,twice_angle (V^(2^j:ℕ))]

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
