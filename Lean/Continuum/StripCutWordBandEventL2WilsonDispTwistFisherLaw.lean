import StripCutWordBandEventL2WilsonDispTwistFisherInvariance
import StripCutWordBandEventL2WilsonDispTwistCondMarginal
/-! Positive version of the conditional likelihood and its exact change of measure. -/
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


variable {μ ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {r : Y → ℝ}

omit [IsFiniteMeasure ν] in
lemma positive (h : Conditional.Comparison μ ν r) :
    Conditional.Comparison μ ν (fun y => max (r y) 0) := by
  have t : r =ᵐ[μ] (fun y => max (r y) 0) := by
    filter_upwards [h.nn] with x a
    exact (max_eq_left a).symm
  refine ⟨h.meas.max measurable_const,h.mem.ae_eq t,?_⟩
  intro S s
  exact (integral_congr_ae (ae_restrict_of_ae t.symm)).trans (h.event s)

theorem law_eq (h : Conditional.Comparison μ ν r) :
    ν = μ.withDensity (fun y => ENNReal.ofReal (r y)) := by
  ext S s
  rw [withDensity_apply _ s,← ofReal_integral_eq_lintegral_ofReal
    ((h.mem.integrable (by norm_num)).integrableOn) (ae_restrict_of_ae h.nn),h.event s]
  exact (ENNReal.ofReal_toReal (measure_ne_top ν S)).symm

lemma integrate (h : Conditional.Comparison μ ν r) (b : ∀ y, 0 ≤ r y) (f : Y → ℝ) :
    (∫ y, f y ∂ν) = ∫ y, r y * f y ∂μ := by
  rw [law_eq h,integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (b _),smul_eq_mul]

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
