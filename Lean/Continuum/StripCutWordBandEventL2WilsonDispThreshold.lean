import StripCutWordBandEventL2WilsonDispVariance
/-! Two-sided comparison with the probability of bounded accumulated dispersion. Only the real spatial marginal is integrated. -/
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

variable [IsProbabilityMeasure μ₀]

def below (r : ℕ) (E : Finset (Plane.Edge N)) (c : ℝ) := {X | total r E X ≤ c}

lemma below_meas (r : ℕ) (E : Finset (Plane.Edge N)) (c : ℝ) :
    MeasurableSet (below r E c) :=
  measurableSet_le (total_cont r E).measurable measurable_const

theorem split_upper (r : ℕ) (E : Finset (Plane.Edge N)) (c : ℝ) :
    damping μ₀ r E ≤ μ₀.real (below r E c) + exp (-c) := by
  have m := below_meas r E c
  have b : Integrable ((below r E c).indicator (1 : Links N → ℝ)) μ₀ :=
    (integrable_const (1:ℝ)).indicator m
  have h (X : Links N) :
      exp (-total r E X) ≤ (below r E c).indicator (1 : Links N → ℝ) X + exp (-c) := by
    by_cases u : X ∈ below r E c
    · rw [Set.indicator_of_mem u,Pi.one_apply]
      exact (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (total_nn r E X))).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    rw [Set.indicator_of_notMem u,zero_add]
    exact Real.exp_le_exp.mpr (neg_le_neg (le_of_not_ge u))
  rw [← integral_indicator_one m]
  have l := integral_mono (damping_int (μ₀:=μ₀) r E) (b.add (integrable_const (exp (-c)))) h
  simp only [Pi.add_apply] at l
  rw [integral_add b (integrable_const _),integral_const,probReal_univ,one_smul] at l
  exact l

theorem split_lower (r : ℕ) (E : Finset (Plane.Edge N)) (c : ℝ) :
    exp (-c) * μ₀.real (below r E c) ≤ damping μ₀ r E := by
  have m := below_meas r E c
  rw [← integral_indicator_one m,← integral_const_mul]
  refine integral_mono ((integrable_const (μ:=μ₀) (1:ℝ)).indicator m |>.const_mul _)
    (damping_int r E) (fun X => ?_)
  by_cases u : X ∈ below r E c
  · rw [Set.indicator_of_mem u,Pi.one_apply,mul_one]
    exact Real.exp_le_exp.mpr (neg_le_neg u)
  rw [Set.indicator_of_notMem u,mul_zero]
  exact (exp_pos _).le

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
