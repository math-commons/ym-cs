import MixedFamily
import IntegralSeries
/-!
# The actual coarse integral has an absolute logarithm in the low field
-/
set_option autoImplicit false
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

variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)

open MeasureTheory YMCS.Occurrence YMCS.OutputRow YMCS.Vertices
open TwoFields.Coarse
variable [LinearOrder (Free l M)]

open YMCS.AnalyticHistory YMCS.Ward
variable (T : Parameters) (F₀ : TwoFields.Source l M (AngleSlot M))
  (det₀ : Dens M)

theorem mixed_integral_series
    (hl : 2 ≤ l.val) (b₀ : TwoFields.Anchors S (TwoFields.corners l M) K (discounted F₀ T))
    (t₀ : TwoFields.Coarse.Ready S K T) (hp : pays S.disk.data.pos.le D det₀) :
    ∃ (c : ℂ) (g : Dens M), pays S.disk.data.pos.le (D+1) g ∧
    ∀ (u : AngleSlot M → ℝ) (hu : Propagation.Box u),
      Complex.exp (c + YMCS.SeriesGradient.total g u) =
        Complex.exp (YMCS.SeriesGradient.total det₀ u) * mixIntegral S T F₀ u hu := by
  let q₀ := TwoFields.corners l M
  have a₀ := S.disk.data.pos
  have e := YMCS.Mixed.enter (weighted S q₀ F₀) T volume triple_dim (mixed_row S q₀ F₀ b₀ t₀) t₀.slack
    TwoFields.external (v := multiplier S q₀)
    (p := TwoFields.Coarse.root) (q := TwoFields.Coarse.place q₀) (L := positions q₀)
    (fineMark M) id a₀.le (T := TwoFields.coordinates)
    (TwoFields.unit_coordinates a₀ M)
    (fun _ _ => mul_le_mul_of_nonneg_right (no_loss S hl) dist_nonneg)
    (slots q₀) TwoFields.cellOf locate (fun _ => rfl) det₀ hp
    (TwoFields.pack T.tp (T.tp.trans t₀.slack) t₀.grouped)
    (rate_pos S) (size_nn q₀) (contains S q₀ F₀) (cover q₀) (reduction S q₀)
  refine ⟨removed S q₀ F₀ volume TwoFields.coordinates det₀ T,_,e.1,fun u hu => ?_⟩
  have z₀ := e.2 (unitPoint u hu)
  simp only [TwoFields.read_coordinate] at z₀
  simp only [YMCS.SeriesGradient.total,eval_eq _ _ hu]
  exact z₀


#print axioms mixed_integral_series
end
end YMCS.Torus.Vacuum.Slice.Continuation
