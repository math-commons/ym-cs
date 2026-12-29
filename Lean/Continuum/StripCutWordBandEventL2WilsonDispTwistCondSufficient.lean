import StripCutWordBandEventL2WilsonDispTwistCondRadial
/-! The likelihood of the full group variable factors through the scalar trace without any loss. -/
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

variable {μ ν : Measure SU} {r : SU → ℝ}

theorem radial_comparison [IsFiniteMeasure μ] (a : Central μ) (b : Central ν)
    (d : Comparison μ ν r) :
    Comparison (μ.map halfTrace) (ν.map halfTrace) (radial r) := by
  have h := radial_meas d.meas
  have t := continuous_half.measurable
  refine ⟨h,?_,?_⟩
  · rw [memLp_map_measure_iff h.aestronglyMeasurable t.aemeasurable]
    exact d.mem.ae_eq (radial_eq a b d).symm
  intro S s
  rw [setIntegral_map s h.aestronglyMeasurable t.aemeasurable,Measure.real,Measure.map_apply t s]
  exact (integral_congr_ae (ae_restrict_of_ae (radial_eq a b d))).trans (d.event (t s))

theorem sufficient [IsFiniteMeasure μ] (a : Central μ) (b : Central ν)
    (d : Comparison μ ν r) {s : ℝ → ℝ} (e : Comparison (μ.map halfTrace) (ν.map halfTrace) s) :
    s ∘ halfTrace =ᵐ[μ] r := by
  have h := e.unique (radial_comparison a b d)
  have y : s ∘ halfTrace =ᵐ[μ] radial r ∘ halfTrace :=
    ae_of_ae_map (f:=halfTrace) continuous_half.measurable.aemeasurable h
  exact y.trans (radial_eq a b d)

theorem sufficient_cost [IsFiniteMeasure μ] (a : Central μ) (b : Central ν)
    (d : Comparison μ ν r) {s : ℝ → ℝ} (e : Comparison (μ.map halfTrace) (ν.map halfTrace) s)
    {T : Set ℝ} (h : MeasurableSet T) :
    power (μ.map halfTrace) s T = power μ r (halfTrace ⁻¹' T) := by
  rw [power,power,setIntegral_map h (e.meas.pow_const 2).aestronglyMeasurable
    continuous_half.measurable.aemeasurable]
  exact integral_congr_ae (ae_restrict_of_ae
    ((sufficient a b d e).mono fun _ q => congrArg (· ^ 2) q))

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
