import JointArgument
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

open ScoreRows.Propagation.Conversion (mix)
lemma mark_eq (i : Letter l M) : Conversion.expand (marks l M i) = mix l M i := by
  cases i <;> rfl

lemma transport_cost {ν : ℝ} (hn : 0 ≤ ν) (rate : ν ≤ r*(1/l.val))
    (i : Site (fine l M)) (G : Series (Letter l M)) :
    cost (w (mix l M) hn {locate i}) G ≤
      cost (w (marks l M) hr {scaledSite l i}) G := by
  have f : Rows (Conversion.expand ∘ marks l M) (mix l M) hn 1 variableRow := by
    intro k
    rw [Function.comp_apply,mark_eq,variableRow,atomCost]
    simp [w,Finsupp.support_single]
  have h := AbsoluteComposition.move (mix l M) hn (marks l M) hr
    {scaledSite l i} Conversion.expand G variableRow (Conversion.expanding rate) f
  rw [Set.image_singleton,AbsoluteComposition.identity] at h
  exact h

end
end YMCS.Torus.Vacuum.Slice.Continuation
