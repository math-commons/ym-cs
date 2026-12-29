import StripCutWordBandEventL2WilsonDispNeed
/-! A change of measure by the actual attenuation factor turns the integrated deficit comparison into an exponential comparison with no truncation loss. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}
variable [IsFiniteMeasure μ₀] {E : Finset (Plane.Edge N)}

def tilted (μ₀ : Measure (Links N)) (r : ℕ) (E : Finset (Plane.Edge N)) :=
  μ₀.withDensity (fun X => ENNReal.ofReal (exp (-total r E X)))

lemma tilt_finite (r : ℕ) (E : Finset (Plane.Edge N)) : IsFiniteMeasure (tilted μ₀ r E) := by
  have u : Integrable (fun X => exp (-total r E X)) μ₀ :=
    integrable_test ⟨_,Real.continuous_exp.comp (total_cont r E).neg⟩
  exact isFiniteMeasure_withDensity_ofReal u.2

omit [IsFiniteMeasure μ₀] in
lemma tilt_integral (r : ℕ) (E : Finset (Plane.Edge N)) (f : Links N → ℝ) :
    (∫ X, f X ∂tilted μ₀ r E) = ∫ X, exp (-total r E X)*f X ∂μ₀ := by
  have h : Measurable (fun X => ENNReal.ofReal (exp (-total r E X))) :=
    (Real.continuous_exp.comp (total_cont r E).neg).measurable.ennreal_ofReal
  rw [tilted,integral_withDensity_eq_integral_toReal_smul h
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (exp_pos _).le]

lemma tangent (x y : ℝ) : exp (-x) + exp (-x)*x - exp (-x)*y ≤ exp (-y) := by
  have q := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x-y)) (exp_pos (-x)).le
  rw [← Real.exp_add,show -x+(x-y) = -y by ring] at q
  linarith only [q]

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
