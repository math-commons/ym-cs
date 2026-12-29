import MaskedAllocation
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
variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)
open Comparison MeasureTheory YMCS.Vertices
open Forest (LawIndex component)
open YMCS.RootSplit
variable {Λ : ℝ} {U : Field (fine l M)} {R : Field M} {I : Laws (fine l M)}

open MeasureTheory YMCS.Occurrence YMCS.OutputRow YMCS.Vertices
open TwoFields.Coarse
variable [LinearOrder (Free l M)]

variable (T : Parameters) (F₀ : TwoFields.Source l M (AngleSlot M))
  (b₀ : TwoFields.Anchors S (TwoFields.corners l M) K F₀)
  (t₀ : TwoFields.Coarse.Ready S K T)

lemma keep_value (Y : Modes l M) (hY : ∀ i, ‖Y i‖ ≤ T.δ/T.t) (D : Finset (Free l M)) :
    keep T D Y = active D Y := by
  funext i
  simp [keep,Input.clip,active,hY]

include b₀ t₀
theorem masked_read (D : Finset (Free l M)) (L : Modes l M → ℂ)
    (e : ∀ Y : Modes l M, ∀ hY : Propagation.Box (atSource S T Y),
      Complex.exp (evaluateSource F₀ T.t u (atSource S T Y) hu hY) = L Y) :
    maskedActual S T F₀ u hu D =
      ∫ Y, L (active D Y) ∂YMCS.Conditioned.product volume (T.δ/T.t) := by
  refine (TwoFields.Coarse.read S _ F₀ b₀ t₀ (Conversion.coord (unitPoint u hu))
    (fun i => (unitPoint u hu).le _) D volume).trans ?_
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) volume (div_pos (T.tp.trans_le T.td) T.tp)]
    with Y hY
  rw [← keep_value T Y hY D]
  exact e _ (atSource_small S T _ (kept T D Y) t₀.toTuning)

end
end YMCS.Torus.Vacuum.Slice.Continuation
