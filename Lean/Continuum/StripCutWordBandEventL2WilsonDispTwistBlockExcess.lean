import StripCutWordBandEventL2WilsonDispTwistBlockImpact
/-! Separate the gauge contribution from the signed determinant change in a pair of opposed bends. -/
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

def priceAt (β : ℝ) (d : ℕ) (V : SU) := 6*β*d*(1-halfTrace V)

lemma priceAt_nn (g : 0 ≤ β) (d : ℕ) (V : SU) : 0 ≤ priceAt β d V :=
  mul_nonneg (by positivity) (sub_nonneg.mpr ((le_abs_self _).trans (half_bounds _)))

def slack (β : ℝ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) (U : Field N) :=
  Conditional.weight β (bend p V d U) + Conditional.weight β (bend p V⁻¹ d U) -
    2 * exp (-priceAt β d V) * Conditional.weight β U

theorem slack_nn (h : Straight p d a) (g : 0 ≤ β) (V : SU) (U : Field N) :
    0 ≤ slack β p d V U := by
  unfold slack Conditional.weight
  rw [sub_nonneg,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (gauge_pair h g V U le_rfl) (norm_pos N β).le

def changeAt (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) (U : Field N) :=
  Conditional.weight β (bend p V d U) * (realTilt β k U - realTilt β k (bend p V d U))

def remaining (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) (U : Field N) :=
  changeAt β k p d V U + changeAt β k p d V⁻¹ U - slack β p d V U * realTilt β k U

lemma split_delta (β : ℝ) (k : ℤ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) (U : Field N) :
    delta β k p d V U = 2*(1-exp (-priceAt β d V))*rho β k U + remaining β k p d V U := by
  simp only [delta,rho_split,remaining,changeAt,slack]
  ring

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
