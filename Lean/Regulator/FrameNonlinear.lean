import FrameLinear
import CenterFirst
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
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Smoothing.MatrixData
variable {P₀ : Potential l M} {S₀ : EdgeRows l M} {c a R₀ L₀ : ℝ}

def Contract (l : ℕ+) (M : Shape) (a : ℝ) (U : Field (fine l M)) :=
  ∃ (w : Space (fine l M)) (g : Frames (fine l M)), ‖w‖ ≤ a/2 ∧
    (∀ x, g (Cells.start l x) = 1) ∧ lift w = rotate g U

theorem nonlinear_frame (l : ℕ+) {R₀ c : ℝ} (h : 0 ≤ R₀)
    (s : 0 ≤ c) (d : c ≤ 1/8) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
      {B : Branch l M β τ A} {P₀ : Potential l M} {S₀ : EdgeRows l M},
      Representative B P₀ S₀ R₀ c → ∀ {a : ℝ}, 0 ≤ a → a ≤ δ →
      ∀ {v : Space M}, ‖v‖ ≤ a → ∀ {w : Space (fine l M)},
      (∀ e i, |w e i - fill (Slice.response B v) e i| ≤ a/8) →
      Contract l M a (lift w) := by
  have w : 1 ≤ 1 + treePrice l R₀ c := le_add_of_nonneg_right (by unfold treePrice; positivity)
  obtain ⟨δ,p,f⟩ := Triangle.reduce w
  refine ⟨δ,p,?_⟩
  intro M β τ A B P₀ S₀ o a j k v u w y
  let T := framePulse P₀ v
  let z := fun e : Edge l M => (T e.1,w e,T (step e.1 e.2))
  have eq (e : Edge l M) := f j k (T e.1) (w e) (T (step e.1 e.2))
    (pulse_bound o h s j u _) (pulse_bound o h s j u _) (pulse_sum o h d j u y e)
  refine ⟨fun e => Triangle.chart (z e),fun x => curve (T x) 1,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun e => (eq e).2),?_,funext fun e => (eq e).1⟩
  intro x
  have zero : T (Cells.start l x) = 0 := by
    funext i
    simp [T,framePulse,o.corner,Smoothing.MatrixData.pairing]
  dsimp only
  rw [zero,YMCS.Ward.Link.unit_curve]

end
end YMCS.Torus.Vacuum.Slice.Continuation
