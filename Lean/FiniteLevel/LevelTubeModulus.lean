import LevelTubeGauge
/-!
# One modulus of continuity for the coordinate inverse in all volumes
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
variable {l : ℕ+} {M : Shape} {τ β r q a u s p α K t δ w : ℝ}
  {W : Comparison.Window l M} {A : Field (fine l M) → ℝ}
  {V : Field M} {U : Field (fine l M)}
  {Z : Form (Slice.bare l M τ A V U)}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {h b ε η : ℝ} {n d : ℕ}

def Stable (q : ℝ) : Prop := ∀ ε : ℝ, 0 < ε →
  ∃ η : ℝ, 0 < η ∧ ∀ {M : Shape} {V T : Field M}, Small q V →
    (∀ e, op.d (T e) (V e) < η) →
      ‖coord T - coord V‖ < ε ∧ lift (coord T) = T

theorem stable : ∃ q : ℝ, 0 < q ∧ Stable q := by
  obtain ⟨r,hr,f⟩ := from_link zero_lt_one
  let N : Shape := fun _ => 1
  let S := Metric.closedBall (1 : SU) (r/2)
  have c : ContinuousOn Angular.get S := by
    intro x j
    have z : Small r (fun _ => x : Field N) := by
      intro e
      rw [deq]
      exact (Metric.mem_closedBall.mp j).trans_lt (half_lt_self hr)
    have i : Continuous (fun y : SU => (fun _ => y : Field N)) :=
      continuous_pi fun _ => continuous_id
    exact ((continuous_apply (0,0)).continuousAt.comp
      ((f z).2.2.comp (i.continuousAt (x:=x)))).continuousWithinAt
  refine ⟨r/4,by positivity,?_⟩
  intro ε he
  obtain ⟨η,hη,g⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (1 : SU) (r/2)).uniformContinuousOn_of_continuous c) ε he
  refine ⟨min η (r/4),by positivity,?_⟩
  intro M V T v k
  have z (e) := lt_min_iff.mp (k e)
  have j : Small (r/2) T := by
    intro e
    exact (op.triangle _ (V e) _).trans_lt
      ((add_lt_add (z e).2 (v e)).trans_eq (by ring))
  refine ⟨(pi_norm_lt_iff he).mpr ?_,(f (small_mono j (half_le_self hr.le))).2.1⟩
  intro e
  change ‖Angular.get (T e) - Angular.get (V e)‖ < ε
  rw [← dist_eq_norm]
  apply g
  · exact Metric.mem_closedBall.mpr (by rw [← deq]; exact (j e).le)
  · exact Metric.mem_closedBall.mpr (by rw [← deq]; exact (v e).le.trans (by linarith))
  · rw [← deq]
    exact (z e).1

#print axioms stable

end YMCS.Level.PureGuard
