import StripCutWordBandEventL2WilsonDispTwistFisherSquare
/-! Weighted triangle inequality for a composition of two actions. -/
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

lemma shift_meas (h : DensityOK H) (t : MeasurePreserving T (prior N) (prior N)) :
    Measurable (shift H T) :=
  (((h.meas.comp t.measurable).sqrt.sub h.meas.sqrt).pow_const 2)

lemma chain (h : DensityOK H) (t : MeasurePreserving T (prior N) (prior N))
    (s : MeasurePreserving S (prior N) (prior N)) (r : ℝ) :
    r * cost H (T ∘ S) ≤ (r+1) * cost H T + (r+1)*r * cost H S := by
  have a : Integrable (fun U => shift H T (S U)) (prior N) :=
    s.integrable_comp_of_integrable (shift_int h t)
  unfold cost
  rw [← change s (shift_meas h t),← integral_const_mul,← integral_const_mul,
    ← integral_const_mul,← integral_add (a.const_mul _) ((shift_int h s).const_mul _)]
  refine integral_mono ((shift_int h (t.comp s)).const_mul _)
    ((a.const_mul _).add ((shift_int h s).const_mul _)) ?_
  intro U
  simp only [shift,comp_apply]
  linarith only [sq_nonneg ((√(H (T (S U))) - √(H (S U))) - r * (√(H (S U)) - √(H U)))]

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
