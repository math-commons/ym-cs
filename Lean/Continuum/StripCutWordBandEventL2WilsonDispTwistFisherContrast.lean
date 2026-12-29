import StripCutWordBandEventL2WilsonDispTwistFisherSquare
/-! Any bounded positive readout that drops under a rotation forces a square-root displacement. -/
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

lemma root_ineq {x y f : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (e : 0 ≤ f) (z : f ≤ 1) :
    f*x ≤ 3*(√x-√y)^2 + 3/2*(f*y) := by
  have q : x ≤ 3*(√x-√y)^2 + 3/2*y := by
    linarith only [sq_nonneg (2*√x-3*√y),Real.sq_sqrt a,Real.sq_sqrt b]
  linarith only [mul_le_mul_of_nonneg_left q e,
    mul_le_of_le_one_left (sq_nonneg (√x-√y)) z]

lemma test_int (h : DensityOK H) {f : Field N → ℝ} (b : Measurable f)
    (a : ∀ U, 0 ≤ f U) (z : ∀ U, f U ≤ 1) :
    Integrable (fun U => f U * H U) (prior N) := by
  refine h.finite.mono' (b.mul h.meas).aestronglyMeasurable (.of_forall fun U => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (a U) (h.nn U))]
  exact mul_le_of_le_one_left (h.nn U) (z U)

theorem contrast (h : DensityOK H) (t : MeasurePreserving T (prior N) (prior N))
    {f : Field N → ℝ} (b : Measurable f) (a : ∀ U, 0 ≤ f U) (z : ∀ U, f U ≤ 1) :
    (∫ U, f U * H U ∂prior N) ≤ 3*cost H T +
      3/2*(∫ U, f (T U) * H U ∂prior N) := by
  have c : Measurable (fun U => f (T U)) := b.comp t.measurable
  have y := test_int h c (fun _ => a _) (fun _ => z _)
  have v : Measurable (fun U => f U * H U) := b.mul h.meas
  rw [← change t v,cost,← integral_const_mul,← integral_const_mul,
    ← integral_add ((shift_int h t).const_mul _) (y.const_mul _)]
  exact integral_mono (test_int (h.comp t) c (fun _ => a _) (fun _ => z _))
    (((shift_int h t).const_mul _).add (y.const_mul _))
    (fun _ => root_ineq (h.nn _) (h.nn _) (a _) (z _))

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
