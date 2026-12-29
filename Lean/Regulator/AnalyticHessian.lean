import StationaryEncoding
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

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}

def HessianAt (R : MixedRecipe b y) (F : Entries l M → Series (Letter l M))
    (X : Slot l M → OutputSeries M) (σ t : ℝ) : SeriesMat l M :=
  Matrix.of fun i j => physicalSize y • projectReal
    (subst (entryKernel R F i j) (inputRows X σ t b y))

variable (R : MixedRecipe b y) (k : AnchoredCost F hr K (placeAt l M))
    (c : ScoreRows.Chart B hr σ (b/4) t X) (ps : 0 < σ) (p : 0 < t) (a : t ≤ 1/2)
    (z : factor b y * σ < 1/2)

include R c ps p a z in
lemma fits_input (ha : 0 ≤ α) (le : α ≤ r) :
    Rows (mixedAt l M) (rawMark l M) ha 1 (inputRows X σ t b y) := by
  intro i
  have h := input_bound c R.input R.step ps p a i
  exact le_trans (WilsonFree.cost_le _ _ (fun m =>
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right le Metric.diam_nonneg)) _)
    (h.trans (z.le.trans (by norm_num)))

include R c ps p a z k
lemma hessian_entry (i j : Slot l M) (ha : 0 ≤ α) (le : α ≤ r/4) (nn : 0 ≤ K) :
    cost ((geo l M ha).edge i j) (HessianAt R F X σ t i j) ≤
      weightAt (r/4) (physicalSize y*K) i j := by
  have e : 0 ≤ r/2 := by positivity
  have h := AbsoluteComposition.move (rawMark l M) ha (mixedAt l M) e
    {anchor l M j.1} id (entryKernel R F i j) (inputRows X σ t b y)
    (fun _ _ => mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)
    (fits_input R c ps p a z ha (by linarith))
  rw [Set.image_id] at h
  have g := ps_pos R.step
  rw [HessianAt,Matrix.of_apply,scaleCost,abs_of_pos g]
  refine (mul_le_mul_of_nonneg_left (project_price _ _) g.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (pair_weight loc (rawMark l M) ha i j _) g.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (h.trans (kernel_spatial R k i j)) (Real.exp_pos _).le) g.le).trans ?_
  unfold weightAt
  rw [← mul_assoc (Real.exp _),← Real.exp_add]
  rw [mul_comm (physicalSize _),mul_assoc,mul_comm K]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Real.exp_le_exp.mpr
  unfold loc
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg

theorem hessian_matrix (g : 0 < r) (ha : 0 ≤ α) (le : α ≤ r/4) (nn : 0 ≤ K) :
    KernelRows.Rows (geo l M ha) (HessianAt R F X σ t) (shellFee l (r/4) (physicalSize y*K)) :=
  fun i => (sum_le_sum fun j _ => hessian_entry R k c ps p a z i j ha le nn).trans
    (slot_shell (by positivity) (mul_nonneg (ps_pos R.step).le nn) i)

end
end YMCS.Torus.Vacuum.Slice.Continuation
