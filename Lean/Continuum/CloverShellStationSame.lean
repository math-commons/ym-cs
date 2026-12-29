import CloverShellStationValue
/-! Frame covariance transfers the estimate for a single link while allowing a different frame at every parent. -/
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


open scoped Matrix.Norms.L2Operator
open Forest (separation)
open Real
variable {V : Field M} {C₀ K S F P : ℝ}


open ScoreRows.Propagation.Assembly.Moving.Retained
variable {E : Branch l M β τ A} {s : Layer t} {n : ℕ}
open YMCS.Marked.Shell.MarkFlow (radius radius_zero radius_nn coreCut)

def centerPrice (r t : ℝ) := (3 * (exp (3*r)/t) + 1) * Forest.viewPrice r

lemma centerPrice_nn (h : 0 < t) : 0 ≤ centerPrice r t := by
  unfold centerPrice Forest.viewPrice
  positivity

lemma local_change (c : LocalChoice B E q d hr σ b t X)
    (pos : 0 < σ*b) (tp : 0 < t) (v : Small q V) (k : 0 ≤ K)
    (e : Site (fine l M) × Axis) (g : Frames M) (y : Small (min q 1) (rotate g V))
    (a : ∀ x j, op.d (rotate g V (x,j)) 1 ≤ K * exp (r*separation x (parent l M e.1))) :
    op.d (E.center V e) (spread l V e) ≤ (3 * (exp (3*r)/t) + 1) * K := by
  have u := small_mono y (min_le_left _ _)
  have h := localized_link c pos tp u (small_mono y (min_le_right _ _)) k e a
  have b₀ : op.d 1 (spread l (rotate g V) e) ≤ K := by
    have f : op.d 1 (spread l (rotate g V) e) = op.d (spread l (rotate g V) e) 1 :=
      norm_sub_rev _ _
    rw [f,spread]
    split
    · simpa only [separation,dist_self,mul_zero,Real.exp_zero,mul_one,down] using a (parent l M e.1) e.2
    rwa [op.zero]
  have w := (op.triangle _ _ _).trans (add_le_add h b₀)
  rw [c.pair.same V g v u,spread_covariant,frame_d] at w
  linarith only [w]

end
end YMCS.Torus.Vacuum.Slice.Continuation
