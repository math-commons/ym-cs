import TransportedField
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
variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
    {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
    {Λ : ℝ}


theorem center_agrees (rep : ReadsCenter B t Y) :
    ∀ᶠ v in 𝓝 (0:AngleSlot M → ℝ), ∀ _hw : Propagation.Box (enter t v),
      readCenter Y t v = B.center (lift (atField t (enter t v))) := by
  have a := enter_limit M t
  filter_upwards [a.eventually rep,((small_field t).comp a).eventually (selected_point B)]
    with v e r hw
  refine Eq.trans (congrArg rawPoint ?_) r
  ext i j
  change (evaluateReal (Y (i,j)) (enter t v)).re = _
  rw [eval_eq _ _ hw,e hw,Complex.ofReal_re]
  rfl

theorem high_agrees (hw : Propagation.Box (enter t u)) (O : Op l M)
    (ev : YMCS.Jacobian.read (unitPoint _ hw) V = mat O) :
    readHigh V t z u x = injection O z x := by
  ext i j
  change z * (∑ k, (evaluateReal (V (i,j) k) (enter t u)).re * x k) =
    z * O (vector x) i j
  rw [apply_op (i,j)]
  refine congrArg (z * ·) (sum_congr rfl (fun k _ => ?_))
  have a : evaluate (unitPoint _ hw) (V (i,j) k) = (O (pulse k.1 k.2) i j:ℂ) :=
    congrArg (fun w => w (i,j) k) ev
  rw [eval_eq _ _ hw,a,Complex.ofReal_re]
  rfl

theorem read_operator (c : PositiveChart Λ q Z V)
    (hw : Propagation.Box (enter t u)) :
    ∃ O, YMCS.Jacobian.read (unitPoint _ hw) V = mat O := by
  obtain ⟨a,b,_,_,_,h⟩ := c.2.2 _ (WilsonFree.unit_real _ hw)
  exact ⟨_,h⟩

theorem center_tends (rep : ReadsCenter B t Y) :
    Tendsto (readCenter Y t) (𝓝 0) (𝓝 1) := by
  have a := enter_limit M t
  have h := (raw_tends.comp (selected_limit B)).comp ((small_field t).comp a)
  refine h.congr' ?_
  filter_upwards [a.eventually Propagation.boxes,center_agrees rep,
    ((small_field t).comp a).eventually (selected_point B)] with v hv e r
  exact r.trans (e hv).symm

end
end YMCS.Torus.Vacuum.Slice.Continuation
