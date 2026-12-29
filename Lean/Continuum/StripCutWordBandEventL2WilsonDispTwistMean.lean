import StripCutWordBandEventL2WilsonDispTwistFubini
import StripCutWordBandEventL2WilsonDispTwistRoot
/-! Integrating the comparison on a positive Haar neighborhood requires no measurable choice of roots. -/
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
lemma inv_average (g : SU → ℝ) (h : Continuous g) :
    (∫ Q, g Q⁻¹ ∂Torus.haar) = ∫ Q, g Q ∂Torus.haar := by
  letI := Vacuum.Slice.right_haar
  have e (R : SU) : (∫ Q, g (Q⁻¹ * R) ∂Torus.haar) = ∫ Q, g Q⁻¹ ∂Torus.haar := by
    simpa only [mul_inv_rev,inv_inv] using
      (integral_mul_left_eq_self (μ:=Torus.haar) (fun Q => g Q⁻¹) R⁻¹)
  have u : Continuous (fun z : SU × SU => g (z.1⁻¹ * z.2)) :=
    h.comp (continuous_fst.inv.mul continuous_snd)
  have s : (∫ Q, ∫ R, g (Q⁻¹ * R) ∂Torus.haar ∂Torus.haar) =
      ∫ R, ∫ Q, g (Q⁻¹ * R) ∂Torus.haar ∂Torus.haar :=
    integral_integral_swap (u.integrable_of_hasCompactSupport (.of_compactSpace _))
  simpa only [integral_mul_left_eq_self,e,integral_const,probReal_univ,one_smul] using s.symm

theorem average_test {g : SU → ℝ} (h : Continuous g) (p : ∀ Q, 0 ≤ g Q)
    (u : ∀ Q ∈ nearId, 2*c ≤ g Q⁻¹ + g Q) :
    c * Torus.haar.real nearId ≤ ∫ Q, g Q ∂Torus.haar := by
  have b : Integrable (nearId.indicator (fun _ => 2*c)) Torus.haar :=
    (integrable_const _).indicator near_open.measurableSet
  have t : Integrable (fun Q => g Q⁻¹) Torus.haar :=
    (h.comp continuous_inv).integrable_of_hasCompactSupport (.of_compactSpace _)
  have y : Integrable g Torus.haar := h.integrable_of_hasCompactSupport (.of_compactSpace _)
  have j := integral_mono b (t.add y) (fun Q => by
    by_cases a : Q ∈ nearId
    · rw [Set.indicator_of_mem a]
      exact u Q a
    rw [Set.indicator_of_notMem a]
    exact add_nonneg (p _) (p _))
  simp only [Pi.add_apply] at j
  rw [integral_indicator near_open.measurableSet,setIntegral_const,smul_eq_mul,
    integral_add t y,inv_average g h] at j
  linarith only [j]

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
