import PreviousPoint
import SmallerRate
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

variable (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {G : Dens (fine l M)} {μ ν : ℝ} {hn : 0 ≤ ν} {hm : 0 ≤ μ}

def sourceSite (l : ℕ+) (M : Shape) (G : Dens (fine l M)) (i : Site (fine l M)) :=
  subst (G i) (toFree l M 1)

theorem site_cost (hl : 2 ≤ l.val) (k : pays hm K G) (i : Site (fine l M)) :
    cost (w (marks l M) (add_nonneg hm hm) {scaledSite l i}) (sourceSite l M G i) ≤ K := by
  have g := AbsoluteComposition.move (marks l M) (add_nonneg hm hm)
    (fineMark (fine l M)) hm {locate i} (Propagation.rescale l M) (G i) (toFree l M 1)
    (short hm hl) (free_price hm l M one_pos le_rfl)
  rw [Set.image_singleton] at g
  exact g.trans (k i)

def sourcePoint (v : Letter l M → ℝ) := (1:ℝ) • unpack (fill (jointCL l M v).2)

lemma source_angle (v : Letter l M → ℝ) :
    lift (atField ρ (sourcePoint v)) = rawPoint (ρ • jointCL l M v).2 := by
  rw [sourcePoint,one_smul,atField,assemble_unpack,rawPoint,Prod.smul_snd,fill_scale]

theorem site_read (G : Dens (fine l M)) (v : Letter l M → ℝ) (hv : Propagation.Box v) :
    YMCS.SeriesGradient.total (sourceSite l M G) v =
      YMCS.SeriesGradient.total G (sourcePoint v) := by
  refine sum_congr rfl fun i _ => apply_rows ?_ hv
    (free_point one_pos le_rfl v hv) (on_angles v hv) _
  exact ImplicitRows.row_norm _ _ _ _ (free_price (le_refl 0) l M one_pos le_rfl)

lemma lower_price {I Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (b : I → Y) (hn : 0 ≤ ν) (hm : 0 ≤ μ) (le : ν ≤ μ) (i : Y) (F : Series I) :
    cost (w b hn {i}) F ≤ cost (w b hm {i}) F :=
  WilsonFree.cost_le _ _ (fun _ => Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right le Metric.diam_nonneg)) _

end
end YMCS.Torus.Vacuum.Slice.Continuation
