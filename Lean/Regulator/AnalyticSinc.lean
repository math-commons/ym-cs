import KernelPatch
import RadialJacobian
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


open YMCS.Radial

lemma regular_sinc {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : I → F} (a : ContDiffAt ℝ ω f p) :
    ContDiffAt ℝ ω (fun x => sinc ‖f x‖ ^ 2) p := by
  by_cases h : f p = 0
  · let X := letter () (1/4)
    let y (x : I) (_ : Unit) := 4 * ‖f x‖ ^ 2
    have m : ContDiffAt ℝ ω y p :=
      contDiffAt_pi.mpr fun _ => contDiffAt_const.mul (a.norm_sq ℝ)
    have n : ‖y p‖ < 1 := by simp [show y p = 0 by ext; simp [y,h]]
    have s := Germ.real (((analytic_eval (jac X) n).comp p m).cexp)
    apply s.congr_of_eventuallyEq
    filter_upwards [m.continuousAt.norm.eventually (gt_mem_nhds n)] with x hx
    have H : ∀ i, |y x i| ≤ 1 := fun i => (norm_le_pi_norm (y x) i).trans (le_of_lt hx)
    have k : cost (w (id : Unit → Unit) (le_refl (0:ℝ)) {()}) X ≤ 1/4 := by
      simp [X,letter,atomCost,w]
    have e := (jac_bound id (le_refl (0:ℝ)) () k (by norm_num) le_rfl).2
      (unitPoint (y x) H) ‖f x‖ (by rw [letter_eval]; simp [y]; ring)
    change _ = (Complex.exp (evaluateReal (jac X) (y x))).re
    rw [eval_eq _ _ H,e,Complex.ofReal_re]
  have e := a.norm ℝ h
  apply ((e.sin.div e (norm_ne_zero_iff.mpr h)).pow 2).congr_of_eventuallyEq
  filter_upwards [a.continuousAt.eventually_ne h] with x hx
  simp [sinc,hx]

end
end YMCS.Torus.Vacuum.Slice.Continuation
