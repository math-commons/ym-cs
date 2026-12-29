import PushedAnalytic
import InteractingMasks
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


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}
variable {G : JointSource l M}


def response (G : JointSource l M) (ε : ℝ) (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) :=
  Complex.exp (∑ i, (↑(ε^surplus i):ℂ)⁻¹ * evaluateReal (G i) (Sum.elim x u))

theorem response_eq (hu : Propagation.Box u) (hx : Propagation.Box x) :
    response G ε u x = Complex.exp (evaluateSource G ε u x hu hx) := by
  have k := joint_equality u x hu hx
  unfold TwoFields.point at k
  simp only [response,evaluateSource,TwoFields.exponentAt,k,eval_eq _ _ (both u x hu hx)]

theorem response_at (a : ContDiffAt ℝ ω f p) (b : ContDiffAt ℝ ω g p)
    (h : ‖f p‖ < 1) (w : ‖g p‖ < 1) :
    ContDiffAt ℝ ω (fun i => response G ε (f i) (g i)) p := by
  have n := (joint_norm _ _).trans_lt (max_lt h w)
  exact (ContDiffAt.sum fun i _ =>
    contDiffAt_const.mul ((analytic_eval (G i) n).comp p (joint_at a b))).cexp

theorem response_rest {S : Scale l m H}
    (a : TwoFields.Anchors S (TwoFields.corners l M) K G)
    (hu : Propagation.Box u) : response G ε u 0 = 1 := by
  have hx : Propagation.Box (0 : Slot l M → ℝ) := by intro i; simp
  rw [response_eq hu hx]
  apply Eq.trans _ Complex.exp_zero
  congr 1
  apply sum_eq_zero
  intro i _
  apply mul_eq_zero_of_right
  change ∑' n, YMCS.Occurrence.power
    (TwoFields.combined (0 : Slot l M → ℝ) (Conversion.coord (unitPoint u hu))) n *
      entry n (G i) = 0
  refine (tsum_congr (g := fun _ => (0:ℂ)) fun n => ?_).trans tsum_zero
  rw [TwoFields.combined,TwoFields.both_power]
  by_cases b : TwoFields.high n = 0
  · rw [a.starts i n (by simp [b,deg,slots]),mul_zero]
  obtain ⟨j,hj⟩ := Finsupp.support_nonempty_iff.mpr b
  have t := Finsupp.mem_support_iff.mp hj
  apply mul_eq_zero_of_left
  apply mul_eq_zero_of_left
  exact prod_eq_zero hj (by simp [t])

end
end YMCS.Torus.Vacuum.Slice.Continuation
