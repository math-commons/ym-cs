import StripCutWordBandEventL2WilsonDispPigeon
/-! A nonnegative function of small average stays small on at least half the reference mass. The statement accepts unnormalized restricted measures. -/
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

variable [IsFiniteMeasure ρ]

theorem half_event {f : X → ℝ} (m : Measurable f) (z : ∀ x, 0 ≤ f x) (h : Integrable f ρ)
    (p : 0 < c) (e : (∫ x, f x ∂ρ) ≤ c * ρ.real Set.univ) :
    ρ.real Set.univ / 2 ≤ ρ.real {x | f x ≤ 2*c} := by
  let S := {x | f x ≤ 2*c}
  have b : MeasurableSet S := measurableSet_le m measurable_const
  have y : Integrable (S.indicator (1 : X → ℝ)) ρ := (integrable_const _).indicator b
  have q (x : X) : 2*c ≤ f x + (2*c)*S.indicator (1 : X → ℝ) x := by
    by_cases u : x ∈ S
    · rw [Set.indicator_of_mem u,Pi.one_apply,mul_one]
      exact le_add_of_nonneg_left (z x)
    rw [Set.indicator_of_notMem u,mul_zero,add_zero]
    exact le_of_not_ge u
  have a := integral_mono (integrable_const (μ:=ρ) (2*c)) (h.add (y.const_mul (2*c))) q
  simp only [Pi.add_apply] at a
  rw [integral_const,smul_eq_mul,integral_add h (y.const_mul _),
    integral_const_mul,integral_indicator_one b] at a
  apply le_of_mul_le_mul_left _ p
  change c * _ ≤ c * ρ.real S
  linarith only [a,e]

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
