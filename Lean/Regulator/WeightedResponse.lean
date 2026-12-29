import UniformForce

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)


lemma invert_high {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] E} (s : T.IsSymmetric) (p : HighForm.Positive T)
    (X : E) : HighForm.root s (HighForm.root s (T X)) = X := by
  let Y := T (HighForm.root s X)
  have h : HighForm.root s Y = X := HighForm.square s p X
  conv_lhs => rw [← h,HighForm.square s p]
  exact h

variable {m K α : ℝ} (d : Decay m K α)
    {F : Space2 l M → ℝ} {W : Form F} (w : Controls m K W) (a : Reach (anchor l M) W.op 26)
    (z : Scaled l M)
open Real

include d w a

theorem weighted_root (X : Space2 l M) {D : ℝ}
    (h : ∀ j, exp (α * dist (anchor l M j) z) * ‖X j‖ ≤ D) (i : Free l M) :
    exp (α * dist (anchor l M i) z) * ‖HighForm.root W.symm X i‖ ≤ rowBound l m K α * D := by
  let r (j : Free l M) := exp (α * dist (anchor l M j) z)
  let v (j : Free l M) := r j • X j
  have f (j) : ‖v j‖ ≤ D := by
    rw [show v j = r j • X j from rfl,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
    exact h j
  let u := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : Free l M => Colour.Triple) i).toLinearMap.comp
    (HighForm.root W.symm)
  change r i * ‖u X‖ ≤ _
  have c : u X = ∑ j, column W i j (X j) := by
    conv_lhs => rw [← split_vec X,map_sum]
    rfl
  rw [c]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (exp_pos _).le).trans ?_
  refine le_trans ?_ (inverse_root_rows d w a i v f)
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have e : column W i j (v j) = r j • column W i j (X j) := by
    have e : (PiLp.single 2 j (v j) : Space2 l M) = r j • PiLp.single 2 j (X j) := by
      apply PiLp.ext
      intro u
      by_cases t : u = j
      · subst u; simp [v]
      · simp [t]
    rw [column,e,map_smul,PiLp.smul_apply]
    rfl
  rw [e,norm_smul,Real.norm_of_nonneg (exp_pos _).le,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [← Real.exp_add,← mul_add]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (dist_triangle _ _ _) d.e.le)

theorem weighted_inverse (X : Space2 l M) {D : ℝ}
    (h : ∀ j, exp (α * dist (anchor l M j) z) * ‖W.op X j‖ ≤ D) (i : Free l M) :
    exp (α * dist (anchor l M i) z) * ‖X i‖ ≤ rowBound l m K α ^ 2 * D := by
  have p := weighted_root d w a z _ (weighted_root d w a z _ h) i
  rwa [invert_high W.symm W.positive,← mul_assoc,← pow_two] at p


end
end YMCS.Torus.Vacuum.Slice
