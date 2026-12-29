import StripCutWordBandEventL2WilsonDispTwistCondProject
import StripCutWordBandEventL2Quadratic
/-! A sharp localized Cauchy inequality, with the exact deficit on a nonnull event. -/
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

variable {X : Type} {m₁ m₂ : MeasurableSpace X} [mX : MeasurableSpace X]
variable {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
variable {S : Set X}

theorem lower (a : MemLp f 2 μ) (S : Set X) :
    (∫ x in S, f x ∂μ)^2 ≤ μ.real S * power μ f S := by
  have b : Integrable (fun x => (1:ℝ) * f x) (μ.restrict S) := by
    simpa [IntegrableOn] using (a.integrable (by norm_num)).integrableOn (s:=S)
  have h := schwarz (g:=fun _ => 1) (w:=f) (integrable_const (1^2)) a.integrable_sq.integrableOn b
  simpa [information,score,power] using h

theorem deficit (a : MemLp f 2 μ) (p : 0 < μ.real S) :
    μ.real S * power μ f S = (∫ x in S, f x ∂μ)^2 +
      μ.real S * power μ (fun x => f x - (∫ y in S, f y ∂μ)/μ.real S) S := by
  have b : Integrable (fun x => (1:ℝ)*f x) (μ.restrict S) := by
    simpa [IntegrableOn] using (a.integrable (by norm_num)).integrableOn (s:=S)
  have h := Density.quadratic (g:=fun _ => 1) (w:=f) (integrable_const (1^2))
    a.integrable_sq.integrableOn b (-((∫ y in S, f y ∂μ)/μ.real S))
  simp only [information,score,one_pow,one_mul,mul_one,setIntegral_const,smul_eq_mul,
    neg_add_eq_sub] at h
  unfold power
  rw [h]
  field_simp
  ring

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
