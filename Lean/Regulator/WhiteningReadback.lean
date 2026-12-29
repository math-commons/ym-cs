import VacuumReadback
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
variable {B : Branch l M β τ A} {r₁ : ℝ} {hr : 0 ≤ r₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}
variable (gate : Gate t) (cover : Covers t q d) (core : AtCore B P Q E q m H r D)
  (hu : ‖u‖ < d) (rep : ReadsCenter B t Y)

variable {μ ν θ : ℝ} (pr : P =ᶠ[𝓝 1] A) (spec : Spectral B t μ Λ ν θ hr Z)


abbrev CoreForm (E : Branch l M β τ P) (t : ℝ) (u : AngleSlot M → ℝ) :=
  Form (Slice.bare l M τ (normalizedAction β P) (expPoint t u) (E.center (expPoint t u)))

include gate cover core pr spec hu

theorem matrix_readback (hw : Propagation.Box (enter t u)) :
    YMCS.Jacobian.read (unitPoint _ hw) Z = mat (hessAt E (angleInput t u)) := by
  apply Matrix.ext
  intro i j
  change evaluate (unitPoint _ hw) (Z i j) = _
  rw [← eval_eq _ _ hw]
  refine continue_real (u := fun a => evaluateReal (Z i j) (enter t a))
    (v := fun a => mat (hessAt E (angleInput t a)) i j) cover.1 ?_
    (fun _ a => hess_at gate cover core a i j) ?_ hu
  · intro a b
    have le := b.trans cover.2.1
    exact (analytic_eval _ ((gate.inside le.le).trans_lt le)).comp a (gate.regular le)
  filter_upwards [hess_germ gate cover core pr spec,(enter_limit M t).eventually
    Propagation.boxes] with a h k
  rw [eval_eq _ _ k]
  exact congrArg (fun T => T i j) (h k)

theorem root_readback (c : PositiveChart Λ θ Z V)
    (hw : Propagation.Box (enter t u)) (W : CoreForm E t u) :
    YMCS.Jacobian.read (unitPoint _ hw) V = mat (YMCS.HighForm.root W.symm) := by
  obtain ⟨O,h,_,_,f,g⟩ := c.2.2 _ (WilsonFree.unit_real _ hw)
  have y₀ : W.op = hessAt E (angleInput t u) := by
    rw [Comparison.unique_form E (core.kinetic.localAt _ (cover.2.2 hu)) W,
      angle_coord gate cover hu,hessAt]
  have eq : O = W.op :=
    mat_faithful (f.symm.trans ((matrix_readback gate cover core hu pr spec hw).trans
      (congrArg mat y₀.symm)))
  subst O
  exact g

end
end YMCS.Torus.Vacuum.Slice.Continuation
