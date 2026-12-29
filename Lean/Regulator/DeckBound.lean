import DeckLogRows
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


open YMCS.HighForm
variable {μ ν θ : ℝ}
  (gate : Gate t) (cover : Covers t q d)
  (core : AtCore B P Q E q m H r D)
  (pr : P =ᶠ[𝓝 1] A)
  (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)

lemma logBudget_nn (nn : 0 ≤ ν) (qq : 0 ≤ θ) (lt : θ < 1) : 0 ≤ logBudget Λ ν θ := by
  have u := sub_pos.mpr lt
  unfold logBudget diskCost
  positivity

include gate cover core pr spec pos in
/-- Read the absolute weighted logarithm entries on the physical chart
using the very same powers as in the stationary scalar. -/
theorem physical_log_rows (pp : 0 < Λ) (nn : 0 ≤ ν) (qq : 0 ≤ θ)
    (hu : ‖u‖ < d) (W : CoreForm E t u) (i j : Free l M) :
    Real.exp (r₁*dist (anchor l M i) (anchor l M j)) *
      ∑ c : Axis, |applyReal W.symm Real.log (pulse j c) i c| ≤ logBudget Λ ν θ := by
  have w := unit_box (gate.inside (hu.trans cover.2.1).le |>.trans (hu.trans cover.2.1).le)
  obtain ⟨O,h,_,k,f,_⟩ := pos.2.2 _ (WilsonFree.unit_real _ w)
  have y₀ : W.op = hessAt E (angleInput t u) := by
    rw [Comparison.unique_form E (core.kinetic.localAt _ (cover.2.2 hu)) W,
      angle_coord gate cover hu,hessAt]
  have eq : O = W.op :=
    mat_faithful (f.symm.trans ((matrix_readback gate cover core hu pr spec w).trans
      (congrArg mat y₀.symm)))
  subst O
  exact log_row_price spec pp nn qq _ _ f W.symm k i j

end
end YMCS.Torus.Vacuum.Slice.Continuation
