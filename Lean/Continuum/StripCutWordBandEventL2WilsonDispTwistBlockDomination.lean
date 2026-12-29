import StripCutWordBandEventL2WilsonDispTwistBlockHaar
/-! Localized Haar domination. The comparison is uniform over all nonnegative continuous untouched factors. -/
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

variable {p : ℕ → Site N × Axis} {a : Axis}
variable {L : Field N → SU} {W : Field N → ℝ} {f : SU → ℝ}

theorem localized (h : Straight p (2^j) a) (g : 0 ≤ β) (s : 0 ≤ K)
    (r : β ≤ K * ((2^j:ℕ):ℝ)) (c : Continuous L) (t : mobile p (2^j) L)
    (b : Continuous f) (n : ∀ A, 0 ≤ f A) (w : Continuous W) (q : ∀ U, 0 ≤ W U)
    (u : Untouched p (2^j) W) :
    price K * mass β (fun U => f (L U) * W U) ≤
      (∫ A, f A ∂Torus.haar) * mass β W := by
  rw [← tilted_avg β c b w,price,mul_right_comm]
  have z (Q : SU) : 0 ≤ read β L W f Q :=
    integral_nonneg fun U => mul_nonneg (mul_nonneg (n _) (q U)) (exp_pos _).le
  apply average_test (tilted_cont β c b w) z
  intro Q l
  obtain ⟨V,y,_,e⟩ := root_control l j
  have a : ((2^j:ℕ):ℝ)^2 * (1-halfTrace V) ≤ 1 := by
    push_cast
    exact e.trans ((le_abs_self _).trans (half_bounds _))
  rw [← y,← mul_assoc]
  exact tilted_compare h g c t b n w q u V (affordable s r a)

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
