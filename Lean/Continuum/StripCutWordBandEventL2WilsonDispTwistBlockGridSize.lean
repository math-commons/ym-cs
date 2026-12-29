import StripCutWordBandEventL2WilsonDispTwistBlockPair
/-! A perimeter-independent bound on the total rotation cost on a sufficiently fine grid. -/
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
namespace Block
variable {k : ℤ}

variable {L M : ℕ} {u B : ℝ} {μ : Measure SU} [IsProbabilityMeasure μ]

lemma fit (z : 0 < L) (p : 0 < B) (h : 32*√B*L ≤ √(n:ℝ)) :
    ∃ m : ℕ, 2*L ≤ m ∧ 32*B*(m:ℝ)^2 < n ∧ (n:ℝ) ≤ (16*√B)^2 * m^2 := by
  have a : 1 ≤ (L:ℝ) := by exact_mod_cast z
  have u : 8*√B ≤ √(n:ℝ) := by
    linarith only [h,mul_le_mul_of_nonneg_left a (Real.sqrt_nonneg B),Real.sqrt_nonneg B]
  obtain ⟨m,q,b⟩ := sizes p u
  have e : (2:ℝ)*L ≤ m := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 16*√B)
    linarith only [h,b]
  have r := pow_le_pow_left₀ (Real.sqrt_nonneg _) b 2
  rw [Real.sq_sqrt (Nat.cast_nonneg _),mul_pow (16*√B)] at r
  exact ⟨m,by exact_mod_cast e,q,r⟩

lemma tiny_bound {Q : SU} (a : (n:ℝ) ≤ (16*√B)^2 * m^2)
    (b : (m:ℝ)^2 * (1-halfTrace Q) ≤ (L:ℝ)^2) :
    (n:ℝ) * (1-halfTrace Q) ≤ (16*√B)^2 * L^2 := by
  have t := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds Q))
  exact (mul_le_mul_of_nonneg_right a t).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left b (sq_nonneg _))

end Block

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
