import ColourProbes

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
namespace ResponseKernel
open Schur.Window
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (old : Solved τ (fine l M) β C A)
    (W : Form (bare l M τ (normalizedAction β A) 1 1))

lemma tint_le (a b : Colour.Triple) (t : ℂ) :
    |tint a b t| ≤ 3 * (‖b‖ * ‖a‖ * ‖t‖) := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have eq : 3 * (‖b‖ * ‖a‖ * ‖t‖) = ∑ _i : Axis, ‖b‖ * ‖a‖ * ‖t‖ := by simp [Axis]
  rw [eq]
  refine sum_le_sum (fun i _ => (Complex.abs_re_le_norm _).trans ?_)
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_conj,Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (PiLp.norm_apply_le _ i)
    (PiLp.norm_apply_le _ i) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

lemma apart_probe {i j : Free l M} (a b : Colour.Triple)
    (d : 26 < dist (anchor l M i) (anchor l M j)) :
    Apart (anchor l M) 26 (probe i a) (probe j b) := by
  intro e f h
  by_cases k : e = i
  · subst e
    have r : f ≠ j := by rintro rfl; linarith
    right
    rw [probe,PiLp.single_apply,if_neg r]
  left
  rw [probe,PiLp.single_apply,if_neg k]

lemma probe_inner (v : Space2 l M) (i : Free l M) (b : Colour.Triple) :
    inner ℝ v (probe i b) = inner ℝ (v i) b := by
  rw [probe,PiLp.inner_apply,sum_eq_single i]
  · rw [PiLp.single_eq_same]
  · intro j _ t
    rw [PiLp.single_apply,if_neg t,inner_zero_right]
  simp

end ResponseKernel
end
end YMCS.Torus.Vacuum.Slice
