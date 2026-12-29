import StripCutWordBandEventL2WilsonDispTwistCondSymmetry
/-! Uniqueness and equivariance of the integrable likelihood ratio. -/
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

variable {μ ν : Measure Y} {r : Y → ℝ} {S : Set Y}

theorem Comparison.unique [IsFiniteMeasure μ] {s : Y → ℝ}
    (a : Comparison μ ν r) (b : Comparison μ ν s) : r =ᵐ[μ] s :=
  ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => (a.mem.integrable (by norm_num)).integrableOn)
    (fun _ _ _ => (b.mem.integrable (by norm_num)).integrableOn)
    (fun _ h _ => (a.event h).trans (b.event h).symm)

variable {μ ν : Measure SU} {r : SU → ℝ}

theorem equivariant [IsFiniteMeasure μ] (a : Central μ) (b : Central ν)
    (d : Comparison μ ν r) (g : SU) : r ∘ turn g =ᵐ[μ] r := by
  refine Comparison.unique ?_ d
  refine ⟨d.meas.comp (turn_meas g),?_,?_⟩
  · rw [← memLp_map_measure_iff d.meas.aestronglyMeasurable (turn_meas g).aemeasurable,
      (a g).map_eq]
    exact d.mem
  intro S s
  have t := turn_meas g⁻¹ s
  have e := setIntegral_map (μ:=μ) t d.meas.aestronglyMeasurable (turn_meas g).aemeasurable
  rw [(a g).map_eq,unturn,d.event t] at e
  have y := Measure.map_apply (μ:=ν) (turn_meas g⁻¹) s
  rw [(b g⁻¹).map_eq] at y
  rw [Measure.real,y]
  exact e.symm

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
