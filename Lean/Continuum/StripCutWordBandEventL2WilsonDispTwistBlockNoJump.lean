import StripCutWordBandEventL2WilsonDispTwistBlockAccount
/-! At level zero the residual term is always nonpositive. -/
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

open Conditional
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}

lemma zero_tilt (β : ℝ) (U : Field N) : realTilt β 0 U = 1 := by
  have t : Torus.Z N β 0 = (norm0 N β : ℂ) := zero_z N β
  have l := Complex.ofReal_ne_zero.mpr (norm_pos N β).ne'
  simp [realTilt,tilt,Torus.determinant,t,div_self l]

lemma no_jump (h : Straight p d a) (g : 0 ≤ β) (L : Field N → SU) (n : ℕ) (V : SU) :
    defect β 0 p d L n V ≤ 0 := by
  apply integral_nonpos
  intro U
  simp only [remaining,changeAt,zero_tilt,sub_self,mul_zero,add_zero,zero_sub,mul_one]
  exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (neg_nonpos.mpr (slack_nn h g V U))

theorem variation_zero (g : 0 ≤ β) (m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2)
    (q : 2^j < A) (n : ℕ) (V : SU) :
    variation β 0 (rail A m l x o) (2^j) (loopAt A m l x o (2^j)) n V ≤
      2*priceAt β (2^j) V :=
  (account g 0 m l x o _ n V).trans (add_le_of_nonpos_right
    (no_jump (route m l x o q).1 g _ _ _))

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
