import BeamActivity
/-!
# Positive lower bounds from every interior spectral interval
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Beam
open Track
open Interlace
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
open Plane Charge.Aux YMCS.TimeCycle
variable {I J : Type} [Fintype I] [Fintype J]


open scoped ENNReal NNReal BoundedContinuousFunction
variable {n : ℕ} {a : ℝ}

variable {ι : Type*} {l : Filter ι} {U : ι → FiniteMeasure Band} {μ : FiniteMeasure Band}

variable {t s : ℝ}

variable {r K : ℝ}

def mask (s : ℝ) (x : Band) : ℝ := max ((x:ℝ)-s) 0 * (1-(x:ℝ))

lemma mask_pos (s : ℝ) (x : Band) : 0 ≤ mask s x :=
  mul_nonneg (le_max_right _ _) (sub_nonneg.mpr x.2.2)

lemma mask_int (μ : FiniteMeasure Band) (s : ℝ) :
    Integrable (mask s) (μ:Measure Band) :=
  (show Continuous (mask s) from by unfold mask; fun_prop).integrable_of_hasCompactSupport
    (.of_compactSpace _)

lemma mask_lower (p : 0 ≤ s) (x : Band) (n : ℕ) :
    s^n * mask s x ≤ (x:ℝ)^(n+1) - (x:ℝ)^(n+2) := by
  rw [pow_succ _ (n+1),← mul_one_sub,pow_succ]
  unfold mask
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr x.2.2)
  rcases le_total s (x:ℝ) with h|h
  · exact mul_le_mul (pow_le_pow_left₀ p h n)
      (max_le (sub_le_self _ p) x.2.1) (le_max_right _ _) (pow_nonneg x.2.1 _)
  rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
  exact mul_nonneg (pow_nonneg x.2.1 _) x.2.1

lemma mask_bound (μ : FiniteMeasure Band) (p : 0 ≤ s) (n : ℕ) :
    s^n * (∫ x, mask s x ∂(μ:Measure Band)) ≤
      heat μ (n+1) - heat μ (n+2) := by
  rw [← integral_const_mul,heat,heat,← integral_sub (kernel_int μ (by positivity))
    (kernel_int μ (by positivity))]
  refine integral_mono ((mask_int μ s).const_mul _) ((kernel_int μ (by positivity)).sub
    (kernel_int μ (by positivity))) ?_
  intro x
  simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Real.rpow_natCast] using
    (show s^n * mask s x ≤ (x:ℝ)^((↑(n+1:ℕ)):ℝ) - (x:ℝ)^((↑(n+2:ℕ)):ℝ) by
      rw [Real.rpow_natCast,Real.rpow_natCast]
      exact mask_lower p x n)

#print axioms mask_lower
#print axioms mask_bound

end Beam
end YMCS.Torus.WilsonLoop.Time
