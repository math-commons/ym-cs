import ClosedSource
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

def collapse (l : ℕ+) (M : Shape) : Letter l M → OutputSeries M :=
  Sum.elim (fun _ => 0) variableRow

def centerTransfer (U : Site (fine l M) → Series (Letter l M)) (i : Site M) :=
  ∑ j : Site (fine l M) with parent l M j = i, subst (U j) (collapse l M)

variable (U : Site (fine l M) → Series (Letter l M))

lemma collapse_price (hr : 0 ≤ r) :
    Rows (marks l M) (rawMark l M) hr 1 (collapse l M) := by
  rintro (i|i)
  · simp only [collapse,Sum.elim_inl,zeroCost,zero_le_one]
  simp [collapse,variableRow,atomCost,w,Finsupp.support_single,marks]

def transferFee (l : ℕ+) (r K : ℝ) := (l.val:ℝ)^3 * (Real.exp (r*3)*K)

theorem transfer_price (k : 0 ≤ K)
    (f : ∀ i, cost (w (marks l M) hr {scaledSite l i}) (U i) ≤ K) :
    pays hr (transferFee l r K) (centerTransfer U) := by
  intro i
  rw [centerTransfer,same_cost hr l]
  refine (sumCost _ _ _).trans ((sum_le_sum (g := fun _ => Real.exp (r*3)*K) ?_).trans ?_)
  · intro j hj
    rw [← (mem_filter.mp hj).2]
    have e := AbsoluteComposition.move (rawMark l M) hr (marks l M) hr
      {scaledSite l j} id (U j) (collapse l M) (fun _ _ => le_rfl) (collapse_price hr)
    rw [Set.image_id] at e
    refine (ImplicitRows.shift _ _ _ (scaledSite l j) _).trans ?_
    exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pin_bound j) hr))
      (e.trans (f j)) (SpatialCost.nonneg _ _) (Real.exp_pos _).le
  rw [sum_const,nsmul_eq_mul,transferFee]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast cube l i) (by positivity)

include hu in
theorem transfer_read :
    YMCS.SeriesGradient.total (centerTransfer U) u =
      YMCS.SeriesGradient.total U (glue u 0) := by
  have hz : Propagation.Box (0:Slot l M → ℝ) := fun _ => by simp
  have hh := glue_box u 0 hu hz
  have e (i) : evaluate (unitPoint u hu) (collapse l M i) = (glue u 0 i:ℂ) := by
    cases i with
    | inl i => simp [collapse,glue]
    | inr i =>
      change evaluate _ (letter i 1) = _
      rw [letter_eval,mul_one]
      rfl
  simp only [YMCS.SeriesGradient.total,centerTransfer,eval_eq _ _ hu,map_sum,sum_fiberwise]
  refine sum_congr rfl fun i _ => ?_
  rw [← eval_eq]
  exact apply_rows (ImplicitRows.row_norm _ _ _ _ (collapse_price (le_refl 0))) hu hh e _

end
end YMCS.Torus.Vacuum.Slice.Continuation
