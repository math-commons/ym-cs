import StripCutWordBandEventL2WilsonDispTwistFisherPure
import StripCutWordBandEventL2WilsonDispTwistFisherBoth
/-! Only the downward part of the geometric midpoint difference of the conditional tilt is needed. -/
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

def shortfall (x y z : ℝ) := max (x - √y*√z) 0

def curvature (F : Field N → ℝ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) (U : Field N) :=
  shortfall (F U) (F (bend p V d U)) (F (bend p V⁻¹ d U))

def deficitAt (β : ℝ) (F : Field N → ℝ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) :=
  ∫ U, curvature F p d V U ∂pureLaw N β

lemma less (h : Model β F L μ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) (U : Field N) :
    0 ≤ curvature F p d V U ∧ curvature F p d V U ≤ F U :=
  ⟨le_max_right _ _,max_le (sub_le_self _ (mul_nonneg
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) (h.nn U)⟩

lemma finite_curvature (h : Model β F L μ) (p : ℕ → Site N × Axis) (d : ℕ) (V : SU) :
    Integrable (fun U => Conditional.weight β U * curvature F p d V U) (prior N) := by
  have e (W : SU) := (h.meas.comp (bend_cont p W d).measurable).sqrt
  have w : Measurable (curvature F p d V) :=
    (h.meas.sub ((e V).mul (e V⁻¹))).max measurable_const
  refine h.ok.finite.mono' ((Conditional.weight_cont _ _).measurable.mul w).aestronglyMeasurable
    (.of_forall fun U => ?_)
  have t := less h p d V U
  have b := (Conditional.weight_pos β U).le
  rw [Real.norm_of_nonneg (mul_nonneg b t.1)]
  exact mul_le_mul_of_nonneg_left t.2 b

lemma shortfall_bound {f g y z : ℝ} (a : 0 ≤ f) :
    f*g - f*shortfall g y z ≤ f*(√y*√z) :=
  by unfold shortfall; linarith only [mul_le_mul_of_nonneg_left (le_max_left (g-√y*√z) 0) a]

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
