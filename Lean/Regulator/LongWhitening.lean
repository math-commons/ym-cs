import LongEstimate
import WeightedResponse

open Matrix Filter Topology Finset Real
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {m K α γ D L θ a : ℝ} (d : Decay m K a)
    {F : Space2 l M → ℝ} {W : Form F} (w : Controls m K W)
    (g : 0 < γ) (n : 0 ≤ D) (r : SplitRate m (K+m) γ (1 + (K+m)⁻¹ * D) L α θ)
    (b : Moment (anchor l M) W.op γ D)

def longCost (l : ℕ+) (m K α θ : ℝ) :=
  highShell l α * ((Real.sqrt (K+m))⁻¹ * (1-θ)⁻¹)

include d w g n r b in
theorem long_whitening :
    Moment (anchor l M) (HighForm.root W.symm) α (longCost l m K α θ) := by
  intro i X u hu
  have nu := (norm_nonneg _).trans (hu i)
  simp at nu
  have k := add_pos d.k d.p
  have q := sub_pos.mpr r.hi
  let T := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i).toLinearMap.comp
    (HighForm.root W.symm)
  change ‖T X‖ ≤ _
  rw [← split_vec X,map_sum,longCost]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (high_shell r.pos i) (by positivity)) nu))
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro j _
  have t := nonlocal_root W.symm (widen d w) d.p k (le_add_of_nonneg_left d.k.le)
    (moment_step b k) g (by positivity) r i j (X j)
  refine t.trans ((mul_le_mul_of_nonneg_left (hu j) (by positivity)).trans_eq ?_)
  rw [show -α * dist (anchor l M i) (anchor l M j) =
    -(2*α) * dist (anchor l M i) (anchor l M j) +
      α * dist (anchor l M i) (anchor l M j) by ring, exp_add]
  ring

theorem moment_weighted {T : Space2 l M →ₗ[ℝ] Space2 l M}
    (w : Moment (anchor l M) T α D) (p : 0 < α) (z : Scaled l M)
    (X : Space2 l M) {R : ℝ} (h : ∀ j, exp (α * dist (anchor l M j) z) * ‖X j‖ ≤ R)
    (i : Free l M) :
    exp (α * dist (anchor l M i) z) * ‖T X i‖ ≤ D * R := by
  rw [mul_comm,← le_div_iff₀ (exp_pos _),mul_div_assoc]
  apply w
  intro j
  have e := h j
  rw [mul_comm,← le_div_iff₀ (exp_pos _)] at e
  refine e.trans ?_
  rw [← mul_div_assoc,div_le_div_iff₀ (exp_pos _) (exp_pos _)]
  have q : 0 ≤ R := (mul_nonneg (exp_pos _).le (norm_nonneg _)).trans (h j)
  have u := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (dist_triangle (anchor l M i) (anchor l M j) z) p.le)
  rw [mul_add,exp_add] at u
  convert! mul_le_mul_of_nonneg_left u q using 1; ring

end
end YMCS.Torus.Vacuum.Slice
