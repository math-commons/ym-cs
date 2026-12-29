import StripCutWordBandEventL2WilsonDispTwistFisherMidpoint
/-! Simultaneous bounds for the group element and its dyadic root. -/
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

structure Close (μ : Measure SU) (d n : ℕ) (u C : ℝ) (V : SU) : Prop
    extends Signal μ d n u C V where
  near : (n:ℝ)*(1-halfTrace (V^d)) ≤ C

theorem find_close (b : 0 < u) :
    ∃ C > 0, ∃ t : ℝ, ∀ (n : ℕ), t ≤ √(n:ℝ) → ∀ μ : Measure SU,
      IsProbabilityMeasure μ → u ≤ movedMean μ n 1 → ∀ j : ℕ, ∃ V, Close μ (2^j) n u C V := by
  obtain ⟨C,a,t,r⟩ := quiet (show 0 < u/8 by positivity)
  refine ⟨2*C,by positivity,t,?_⟩
  intro n e μ h z j
  obtain ⟨Q,v,w,l⟩ := r n e μ h
  obtain ⟨V,f,q⟩ := tiny_root v j a w
  exact ⟨V,⟨z,by rw [f]; exact l,q⟩,by rw [f]; linarith only [w,a]⟩

lemma Signal.budget (y : Signal μ d n u C V) (a : 0 ≤ K) (h : β ≤ K*(d:ℝ)) :
    (n:ℝ)*Block.priceAt β d V ≤ 6*K*C := by
  unfold Block.priceAt
  have t := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds V))
  linarith only [mul_le_mul_of_nonneg_left y.small a,mul_le_mul_of_nonneg_right h
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) d)) t)]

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
