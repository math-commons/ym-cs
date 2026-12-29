import VacuumColumn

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

open Real
lemma sum_columns {T : Space2 l M →ₗ[ℝ] Space2 l M} {γ D : ℝ}
    (g : 0 < γ) (h : 0 ≤ D)
    (b : ∀ (i j : Free l M) (a : Colour.Triple),
      ‖T (probe j a) i‖ ≤ exp (-(2*γ)*dist (anchor l M i) (anchor l M j)) * D * ‖a‖) :
    Moment (anchor l M) T γ (highShell l γ * D) := by
  intro i X u hu
  have nu := (norm_nonneg _).trans (hu i)
  simp at nu
  let F := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i).toLinearMap.comp T
  change ‖F X‖ ≤ _
  rw [← split_vec X,map_sum]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (high_shell g i) h) nu))
  rw [sum_mul,sum_mul]
  refine sum_le_sum (fun j _ => ?_)
  refine (b i j (X j)).trans ((mul_le_mul_of_nonneg_left (hu j) (by positivity)).trans_eq ?_)
  rw [show -γ * dist (anchor l M i) (anchor l M j) =
    -(2*γ) * dist (anchor l M i) (anchor l M j) + γ * dist (anchor l M i) (anchor l M j)
    by ring,exp_add]
  ring

lemma combine_costs {v z x K B γ : ℝ} (g : 0 < γ) (k : 0 < K) (b : 0 < B)
    (p : 0 ≤ x) (u : v ≤ K*x) (a : 26 < z → v ≤ B*exp (-γ*z)*x) :
    v ≤ exp (-(2*(γ/2))*z) * (K*exp (γ*26)+B) * x := by
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_add,add_mul]
  by_cases d : 26 < z
  · rw [mul_comm (exp _) B]
    exact (a d).trans (le_add_of_nonneg_left (by positivity))
  refine u.trans (le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right ?_ p) (by positivity))
  rw [mul_left_comm,← exp_add]
  exact le_mul_of_one_le_right k.le (one_le_exp (by nlinarith))

end ResponseKernel
end
end YMCS.Torus.Vacuum.Slice
