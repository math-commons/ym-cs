import WSignalMass
import SchurLayerMatch
/-!
# The Wilson plan uses the same whitened displacement as the Schur decomposition
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Signal
open Slot YMCS.Curvature.Block
open YMCS.Ward.Path YMCS.HighForm.Series
open Combined.Axial
open scoped RealInnerProductSpace ContDiff
open ScoreRows Propagation.Assembly
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A P : Field (fine l M) → ℝ}
variable {B : Branch l M β τ A} {E : Branch l M β τ P}
variable {t c ε δ m H R K : ℝ} {U : Comparison.Window l M} {s₁ s₂ : Scale l m H}
    (motion : Move s₁ s₂ R K t c ε δ B E U)

include motion

theorem germs : P =ᶠ[𝓝 1] A ∧ E.center =ᶠ[𝓝 1] B.center := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,a,c,_⟩ := motion.data
  exact ⟨a,c.germ⟩

theorem motion_high (W : CoreForm E t 0) :
    ∃ v : Form (Slice.bare l M τ (normalizedAction β A) 1 1), v.op = W.op := by
  refine transfer_form W ?_
  rw [Continuation.exp_zero,center_one]
  filter_upwards [(at_displaced (l := l) (M := M) 1).eventually (germs motion).1] with x hx
  rw [Slice.bare,Slice.bare,normalizedAction,normalizedAction,hx]

theorem link_match (old : Solved τ (fine l M) β C A) (ht : 0 < τ)
    (pos : 0 < ε) (sq : β*ε^2 = (l.val:ℝ)) (W : CoreForm E t 0) :
    YMCS.Curvature.Block.Matched (metric β C) (metric (β/l.val) (Schur.step l M τ C))
      (fun y z => lowLift B y + offsetAt W ε z) := by
  obtain ⟨v,e⟩ := motion_high motion W
  have b : 0 < β := pos_of_mul_pos_left (sq.symm ▸ (by positivity : (0:ℝ) < l.val))
    (sq_nonneg _)
  have step : Real.sqrt (l.val/β) = ε := by
    rw [← sq,mul_div_cancel_left₀ _ b.ne',Real.sqrt_sq pos.le]
  have eq : offsetAt W ε = highLift v := by
    funext z
    rw [YMCS.Curvature.Block.high_offset,step,offsetAt,Slice.offset,Slice.offset,root_eq W v e]
  rw [eq]
  exact compact_match B old ht v

#print axioms germs
#print axioms motion_high
#print axioms link_match
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
