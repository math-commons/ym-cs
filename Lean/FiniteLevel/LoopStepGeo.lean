import LoopStepTriangle
/-!
# Dyadic accumulation of endpoint displacements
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

namespace Step
open Reference Vacuum.Forest

namespace Fan

open Real
lemma two_root : (4:ℝ)/3 ≤ √2 := by
  have h : (4:ℝ)/3 = √((4/3:ℝ)^2) := (Real.sqrt_sq (by norm_num)).symm
  rw [h]
  exact Real.sqrt_le_sqrt (by norm_num)

lemma geo_total (h : ℕ) :
    ∑ n ∈ range (h+1), (√2:ℝ)^n ≤ 4 * (√2:ℝ)^h := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    rw [Finset.sum_range_succ,pow_succ]
    linarith only [ih,mul_le_mul_of_nonneg_right two_root
      (show 0 ≤ (√2:ℝ)^h by positivity)]

lemma weighted {h j : ℕ} {b : ℝ} {g : ℕ → ℝ}
    (l : h ≤ j) (p : 0 ≤ b) (u : ∀ n ≤ h, g n ≤ b) :
    (∑ n ∈ range (h+1), (√2:ℝ)^n / (√2:ℝ)^j * g n) ≤
      4 * b / (√2:ℝ)^(j-h) := by
  calc
    _ ≤ ∑ n ∈ range (h+1), (√2:ℝ)^n / (√2:ℝ)^j * b :=
      Finset.sum_le_sum (fun n a => mul_le_mul_of_nonneg_left
        (u n (Nat.le_of_lt_succ (Finset.mem_range.mp a))) (by positivity))
    _ ≤ 4 * (√2:ℝ)^h / (√2:ℝ)^j * b := by
      rw [← Finset.sum_mul, ← Finset.sum_div]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (geo_total h) (by positivity)) p
    _ = _ := by
      rw [pow_sub₀ _ (by positivity) l]
      field_simp

end Fan

end Step

#print axioms Step.Fan.two_root
#print axioms Step.Fan.geo_total
#print axioms Step.Fan.weighted

end YMCS.Torus.WilsonLoop.Time
