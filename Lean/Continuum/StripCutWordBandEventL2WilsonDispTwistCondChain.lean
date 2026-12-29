import StripCutWordBandEventL2WilsonDispTwistCondScalar
/-! From the local trace to the unprojected paired determinant on precisely the same cylinder. -/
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
namespace Conditional
variable {k : ℤ}

variable {F : Field N → SU} {μ ν : Measure SU} {u H : ℝ}

lemma strip_le (β : ℝ) (k : ℤ) (f : Measurable F) (n : ℕ) (u : ℝ) :
    bill β k (halfTrace ∘ F) (zone n u) ≤ bill β k F (cap n (-16*Real.log u)) := by
  have e := refine_bill β k f continuous_half.measurable (zone_meas n u)
  exact le_trans (le_add_of_nonneg_right (power_nn _ _ _)) e.ge

theorem Certificate.paired (d : Certificate β k F μ ν n u H) (f : Measurable F) :
    H * u^3 ≤ haarCost * pairedCost β k (F ⁻¹' cap n (-16*Real.log u)) :=
  d.lower.trans (mul_le_mul_of_nonneg_left
    ((strip_le β k f n u).trans (bill_le β k f (cap_meas _ _))) haarCost_pos.le)


end Conditional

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
