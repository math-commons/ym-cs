import BilinearShell
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


def RepresentsBlock (T : Bilin l M) (H : Space2 l M →ₗ[ℝ] Space2 l M) :=
  ∀ x y, inner ℝ (H x) y = T x y

variable {T : Bilin l M} {H : Space2 l M →ₗ[ℝ] Space2 l M}

lemma slot_action (u : RepresentsBlock T H) (x : Space2 l M) (i : Slot l M) :
    H x i.1 i.2 =
      ∑ j : Slot l M, flatten x j * T (pulse j.1 j.2) (pulse i.1 i.2) := by
  rw [← test_axis,u]
  conv_lhs => arg 1; rw [← flat_expand x]
  simp only [map_sum,_root_.sum_apply,map_smul,_root_.smul_apply,smul_eq_mul]

lemma thermal_column (u : RepresentsBlock T H) (h : ByEntries T (r+r) K)
    (g : 0 < r) (k : 0 ≤ K) (i : Slot l M) (x : Space2 l M)
    (e : 0 ≤ D)
    (a : ∀ j, ‖x j‖ ≤ Real.exp (r * dist (anchor l M i.1) (anchor l M j)) * D) :
    |H x i.1 i.2| ≤ shellFee l r K * D := by
  rw [slot_action u]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (slot_shell g k i) e))
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  have m : |flatten x j| ≤ _ := (PiLp.norm_apply_le (x j.1) j.2).trans (a j.1)
  refine (mul_le_mul m (h i j) (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold weightAt
  rw [show -(r+r)*dist (anchor l M i.1) (anchor l M j.1) =
    -(r*dist (anchor l M i.1) (anchor l M j.1)) +
      -r*dist (anchor l M i.1) (anchor l M j.1) by ring,Real.exp_add,Real.exp_neg]
  field_simp

theorem shell_moment (u : RepresentsBlock T H) (h : ByEntries T (r+r) K)
    (g : 0 < r) (k : 0 ≤ K) :
    Moment (anchor l M) H r (3 * shellFee l r K) := by
  intro i x d₀ f
  have e := (norm_nonneg _).trans (f i)
  simp only [dist_self,mul_zero,Real.exp_zero,one_mul] at e
  rw [mul_assoc]
  refine triple_sup (mul_nonneg (mul_nonneg
    (mul_nonneg (by norm_num) (shell_pos l g).le) k) e) fun a => ?_
  exact thermal_column u h g k (i,a) x e f

end
end YMCS.Torus.Vacuum.Slice.Continuation
