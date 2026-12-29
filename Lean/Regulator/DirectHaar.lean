import JointArgument
import HaarEvaluation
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

variable (pp : 0 < P.rootFee) (pz : 0 < z) (small : z*P.rootFee ≤ 1/4)

def squareRow (V : SeriesMat l M) (z : ℝ) (i : Free l M) :=
  ∑ k : Axis, (highKick V z (i,k))^2

def haarLog (V : SeriesMat l M) (z : ℝ) (i : Free l M) :=
  Radial.jac (squareRow V z i)

include h pp pz
lemma square_bound (i : Free l M) :
    cost (w (marks l M) P.ha.le {anchor l M i}) (squareRow V z i) ≤
      3*(z*P.rootFee)^2 := by
  rw [squareRow]
  refine (sumCost _ _ _).trans ((sum_le_sum fun k _ => Radial.raise _ _ _
    (kick_price h pz (i,k)) (mul_pos pz pp).le 2).trans_eq ?_)
  simp [Axis]

include small
theorem haar_jac (i : Free l M) :
    cost (w (marks l M) P.ha.le {anchor l M i}) (haarLog V z i) ≤
      8*(3*(z*P.rootFee)^2) ∧
    ∀ (v : Value (Letter l M →₀ ℕ)) (y : ℝ), evaluate v (squareRow V z i) = (y:ℂ)^2 →
      Complex.exp (evaluate v (haarLog V z i)) = ↑((Radial.sinc y)^2) := by
  have e := pow_le_pow_left₀ (mul_pos pz pp).le small 2
  exact Radial.jac_bound _ _ _ (square_bound h pp pz i)
    (by positivity) (by linarith)

include hu hx ev
theorem haar_exp :
    Complex.exp (YMCS.SeriesGradient.total (haarLog V z) (glue u x)) =
      (haarSin (jump O z x):ℂ) := by
  rw [YMCS.SeriesGradient.total,Complex.exp_sum,haarSin,Complex.ofReal_prod]
  refine prod_congr rfl fun i _ => ?_
  rw [eval_eq _ _ (glue_box u x hu hx)]
  apply (haar_jac h pp pz small i).2
  rw [squareRow,← Complex.ofReal_pow,EuclideanSpace.norm_sq_eq]
  simp only [map_sum,map_pow,kick_read u x hu hx _ O ev,Real.norm_eq_abs,sq_abs,
    Complex.ofReal_sum,Complex.ofReal_pow]

end
end YMCS.Torus.Vacuum.Slice.Continuation
