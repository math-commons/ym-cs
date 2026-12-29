import ClassicArgument
import EnergySecond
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

def siteClassic (F : Entries l M → Series (Letter l M)) :
    Origin l M → Series (Letter l M) :=
  Sum.elim (fun i => ∑ a : Axis, F (.inl (i,a))) (fun i => ∑ a : Axis, F (.inr (i,a)))

lemma site_rate (i : Origin l M)
    (k : ∀ j, cost (w (marks l M) hr {placeAt l M j}) (F j) ≤ K) :
    cost (w (marks l M) hr {scaledSite l (whereAt l M i)}) (siteClassic F i) ≤ 3*K := by
  cases i with
  | inl i =>
    simp only [siteClassic,Sum.elim_inl]
    refine (sumCost _ _ _).trans ((sum_le_sum fun a _ => k (.inl (i,a))).trans_eq ?_)
    simp [Axis]
  | inr i =>
    simp only [siteClassic,Sum.elim_inr]
    refine (sumCost _ _ _).trans ((sum_le_sum fun a _ => k (.inr (i,a))).trans_eq ?_)
    simp [Axis]

def joinedClassic (F : Entries l M → Series (Letter l M)) := ∑ i, siteClassic F i

include hu hx
theorem joined_value :
    evaluateReal (joinedClassic F) (glue u x) = YMCS.SeriesGradient.total F (glue u x) := by
  rw [joinedClassic,eval_eq _ _ (glue_box u x hu hx),YMCS.SeriesGradient.total]
  simp only [Fintype.sum_sum_type,siteClassic,Sum.elim_inl,Sum.elim_inr,map_add,map_sum,
    Fintype.sum_prod_type,eval_eq _ _ (glue_box u x hu hx)]

end
end YMCS.Torus.Vacuum.Slice.Continuation
