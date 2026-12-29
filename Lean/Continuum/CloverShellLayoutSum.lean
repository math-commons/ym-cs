import CloverShellLayoutRamp
/-! Summation over all ramps removes the regulator-dependent number of bands. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}

variable {a : ℕ}

theorem gap_change (g : 0 < β) (h : 0 < i) (q : 8+2*(2*i) ≤ s)
    (y : stripCap β k i a b B) (l : RampCap β k (dim s a b) C)
    (z : -penalty β k (2*i) (s+d) a b ≤ D) (p : Label) (j : ℕ) :
    ((2*i:ℕ):ℝ) * ‖bandMean β k (dim s a b) p j -
      bandMean β k (dim (s+d) a b) p j‖ ≤ (Real.exp D*d) * (2*drag B C j) := by
  have u := ramp_change g h q y l z p 1 (by norm_num) j
  have t := ramp_change g h q y l z p (-1) (by norm_num) j
  unfold bandMean gapBand
  rw [avg_sub (sample_cont _ _ _ _ _) (sample_cont _ _ _ _ _),
    avg_sub (sample_cont _ _ _ _ _) (sample_cont _ _ _ _ _),sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity : 0 ≤ ((2*i:ℕ):ℝ))).trans ?_
  rw [mul_add,two_mul (drag B C j),mul_add]
  exact add_le_add u t

theorem partial_change (g : 0 < β) (h : 0 < i) (q : 8+2*(2*i) ≤ s)
    (y : stripCap β k i a b B) (l : RampCap β k (dim s a b) C)
    (z : -penalty β k (2*i) (s+d) a b ≤ D) (p : Label) (m : ℕ) :
    ((2*i:ℕ):ℝ) * ‖partialMean β k (dim s a b) p m -
      partialMean β k (dim (s+d) a b) p m‖ ≤
      (Real.exp D*d) * (amplitude B + amplitude C) := by
  rw [partialMean,partialMean,← sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ ((2*i:ℕ):ℝ))).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun j _ => gap_change g h q y l z p j).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (drag_sum B C m) (by positivity)

end Unpaired

end YMCS.Marked.Shell
end
