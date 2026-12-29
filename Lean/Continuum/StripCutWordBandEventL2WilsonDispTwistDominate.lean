import StripCutWordBandEventL2WilsonDispTwistMean
import StripCutWordBandEventL2WilsonDispTwistDyadic
/-! For a dyadic path with length comparable to inverse lattice spacing, the level-zero Wilson measure has a uniform upper comparison with Haar on its mobile holonomies. -/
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
variable {p : ℕ → Site N × Axis} {V : SU} {x : Site N} {a : Axis}

def price (K : ℝ) := exp (-(6*K)) * Torus.haar.real nearId

theorem price_pos (K : ℝ) : 0 < price K := mul_pos (exp_pos _) near_mass

theorem affordable (s : 0 ≤ K) (r : β ≤ K * (m:ℝ))
    (v : (m:ℝ)^2 * (1-halfTrace V) ≤ 1) :
    6 * β * (m:ℝ) * (1-halfTrace V) ≤ 6*K := by
  have q := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds V))
  linarith only [mul_le_mul_of_nonneg_right r (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) q),
    mul_le_mul_of_nonneg_left v s]

theorem dominate (h : Straight p (2^j) a) (g : 0 ≤ β) (s : 0 ≤ K)
    (r : β ≤ K * ((2^j:ℕ):ℝ)) {L : Field N → SU} (c : Continuous L) (t : mobile p (2^j) L)
    {f : SU → ℝ} (b : Continuous f) (n : ∀ A, 0 ≤ f A) :
    price K * mass β (f ∘ L) ≤
      (∫ A, f A ∂Torus.haar) * ∫ U, Torus.gauge β U ∂prior N := by
  rw [← mean_read β c b,price,mul_right_comm]
  apply average_test (read_cont β c b) (fun Q => read_nn β n Q)
  intro Q z
  obtain ⟨V,w,_,e⟩ := root_control z j
  have u : ((2^j:ℕ):ℝ)^2 * (1-halfTrace V) ≤ 1 := by
    push_cast
    exact e.trans ((le_abs_self _).trans (half_bounds _))
  rw [← w,← mul_assoc]
  exact compare h g c t b n V (affordable s r u)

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
