import IntegralSeries
import HessianNormalization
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
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

open ScoreRows.Propagation.Assembly.Moving
variable {Λ L q₀ : ℝ} (sp : Spectral E y m Λ L q₀ hr Z)

def rawTrace (Λ : ℝ) (Z : SeriesMat l M) (i : Free l M) :=
  (1/2:ℝ) • ∑ k : Axis, logMat Λ Z (i,k) (i,k)
def rawLog (Λ : ℝ) (Z : SeriesMat l M) (x : Site M) :=
  ∑ i : Free l M with TwoFields.cellOf i = x, rawTrace Λ Z i

include sp in
lemma diag_cost (i : Slot l M) :
    cost (w (fineMark M) hr {locate (TwoFields.cellOf i.1)}) (logMat Λ Z i i)
      ≤ Real.exp (r*3) * (diskCost L q₀ * q₀) := by
  rw [same_cost hr l]
  have b := log_diagonal hr E sp i
  have y : dist (Slice.corner l M (TwoFields.cellOf i.1)) (loc i) ≤ 3 :=
    pin_bound (l := l) (M := M) i.1.val.1
  refine (moveCost (rawMark l M) hr _ (loc i) _).trans ?_
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left y hr)) b
    (SpatialCost.nonneg _ _) (Real.exp_pos _).le

include sp in
theorem raw_log_price (a₀ : 0 ≤ L) (p₀ : 0 ≤ q₀) :
    pays hr (logAllowance l r L q₀) (rawLog Λ Z) := by
  intro y
  let U := univ.filter (fun j : Free l M => TwoFields.cellOf j = y)
  let n := 1/2 * (3 * (Real.exp (r*3) * (diskCost L q₀ * q₀)))
  have f (j) (hj : j ∈ U) :
      cost (w (fineMark M) hr {locate y}) (rawTrace Λ Z j) ≤ n := by
    rw [← (mem_filter.mp hj).2,rawTrace,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    refine mul_le_mul_of_nonneg_left ((sumCost _ _ _).trans ?_) (by norm_num)
    simpa [Axis] using sum_le_sum (s := univ) (fun k _ => diag_cost sp (j,k))
  rw [rawLog]
  refine (sumCost _ _ _).trans ((sum_le_sum f).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  have h₀ := sub_pos.mpr sp.upper
  have np : 0 ≤ n := by unfold n diskCost; positivity
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast TwoFields.cell_size (l := l) y) np

include hu in
lemma raw_log_read :
    YMCS.SeriesGradient.total (rawLog Λ Z) u =
      (1/2:ℝ) • evaluate (unitPoint u hu) (logMat Λ Z).trace := by
  simp only [YMCS.SeriesGradient.total,rawLog,eval_eq _ _ hu,map_sum,sum_fiberwise]
  simp only [rawTrace,map_smul,map_sum,← Finset.smul_sum]
  rw [Matrix.trace,Fintype.sum_prod_type,map_sum]
  simp only [map_sum,Matrix.diag_apply]

end
end YMCS.Torus.Vacuum.Slice.Continuation
