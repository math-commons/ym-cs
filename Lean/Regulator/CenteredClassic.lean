import ClassicSites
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

open ScoreRows.Propagation.Assembly.Moving (freeTerm injection)
def cubicRows (F : Entries l M → Series (Letter l M)) (i : Origin l M) :=
  -(TwoFields.strip 2 (siteClassic F i))

include hu hx
lemma cubic_sum :
    YMCS.SeriesGradient.total (cubicRows F) (glue u x) =
      -evaluateReal (TwoFields.strip 2 (joinedClassic F)) (glue u x) := by
  simp only [YMCS.SeriesGradient.total,cubicRows,joinedClassic,
    Assembly.Moving.HighRay.strip_sum,eval_eq _ _ (glue_box u x hu hx),map_neg,map_sum,
    sum_neg_distrib]

theorem cubic_read {L : Space2 l M → ℝ} (W : Form L)
    (read : ∀ v, Propagation.Box v →
      YMCS.SeriesGradient.total F (glue u v) = (L (jump (HighForm.root W.symm) z v):ℂ)) :
    YMCS.SeriesGradient.total (cubicRows F) (glue u x) =
      ((-(L (jump (HighForm.root W.symm) z x) - L 0 - freeTerm z x):ℝ):ℂ) := by
  have eq (v) (hv : Propagation.Box v) := (joined_value u v hu hv (F := F)).trans (read v hv)
  have q₀ : Assembly.Moving.energyGerm L 1 (HighForm.root W.symm) z u (joinedClassic F) 0 := by
    filter_upwards [Propagation.boxes] with v hv
    simp only [one_pow,inv_one,one_mul,sub_zero]
    exact eq v hv
  have e := Assembly.Moving.deleted W u x (joinedClassic F) _ hu hx q₀
  change evaluateReal _ (glue u x) =
    evaluateReal _ (glue u x) - evaluateReal _ (glue u 0) - _ at e
  rw [cubic_sum u x hu hx,e,eq _ hx,eq _ (fun _ => by simp)]
  have a : jump (HighForm.root W.symm) z 0 = 0 :=
    Assembly.Moving.injection_zero _ _
  rw [a,one_pow,inv_one,one_mul,Complex.ofReal_neg,Complex.ofReal_sub,Complex.ofReal_sub]

end
end YMCS.Torus.Vacuum.Slice.Continuation
