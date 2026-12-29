import MovingBudget
import JointValue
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

variable (U : Site (fine l M) → Series (Letter l M))

include hu hx
theorem source_eval (b : ℝ) :
    evaluateSource (allRows F U V z) b u x hu hx =
      (((b^2:ℝ):ℂ))⁻¹ * YMCS.SeriesGradient.total (cubicRows F) (glue u x) +
        (YMCS.SeriesGradient.total (fun i => TwoFields.strip 0 (U i)) (glue u x) +
         YMCS.SeriesGradient.total (fun i => TwoFields.strip 0 (haarLog V z i)) (glue u x)) := by
  have k := joint_equality u x hu hx
  unfold TwoFields.point at k
  simp only [evaluateSource,TwoFields.exponentAt,k,Fintype.sum_sum_type,allRows,
    Sum.elim_inl,Sum.elim_inr,surplus,pow_zero,Complex.ofReal_one,inv_one,one_mul,
    YMCS.SeriesGradient.total,eval_eq _ _ (glue_box u x hu hx),← mul_sum]
  rfl

lemma center_sub {I : Type} [Fintype I] (G : I → Series (Letter l M)) :
    YMCS.SeriesGradient.total (fun i => TwoFields.strip 0 (G i)) (glue u x) =
      YMCS.SeriesGradient.total G (glue u x) - YMCS.SeriesGradient.total G (glue u 0) :=
  strip_zero u x hu hx G

omit hu hx in
lemma jump_zero : jump O z 0 = 0 := injection_zero O z

variable (pp : 0 < P.rootFee) (pz : 0 < z) (small : z*P.rootFee ≤ 1/4)

include h pp pz small ev
theorem volume_eval :
    Complex.exp (YMCS.SeriesGradient.total
      (fun i => TwoFields.strip 0 (haarLog V z i)) (glue u x)) =
      (haarSin (jump O z x):ℂ) := by
  have a := haar_exp u 0 hu (fun _ => by simp) h O ev pp pz small
  rw [jump_zero,show haarSin (0 : Space2 l M) = 1 by simp [haarSin],Complex.ofReal_one] at a
  rw [center_sub u x hu hx,Complex.exp_sub,a,div_one]
  exact haar_exp u x hu hx h O ev pp pz small

end
end YMCS.Torus.Vacuum.Slice.Continuation
