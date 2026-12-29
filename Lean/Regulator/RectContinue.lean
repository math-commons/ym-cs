import RectOperators
import RectIsometry
import DeckContinue
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover
variable {N : Shape} {t b c β ε δ : ℝ}
  {P : Field (fine l M) → ℝ} {E : Branch l M β τ P}
  {u : AngleSlot M → ℝ} {W₀ : Comparison.Window l M}
open YMCS.HighForm
variable (a₀ : Rect M N)
  {P' : Field (fine l N) → ℝ} {E' : Branch l N β τ P'}
  (baseReg : SmoothBranch E t c) (fullReg : SmoothBranch E' t c)


include baseReg fullReg in
lemma centers_extend
    (h : ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ),
      E'.center (a₀.copy (expPoint t u)) = (a₀.finer l).copy (E.center (expPoint t u)))
    (b : ‖u‖ ≤ c) :
    E'.center (a₀.copy (expPoint t u)) = (a₀.finer l).copy (E.center (expPoint t u)) := by
  obtain ⟨s₀,ps,a,baseReg₀⟩ := baseReg
  obtain ⟨s',ps',a',baseReg'⟩ := fullReg
  funext e
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  refine continue_real
    (u := fun w => (E'.center (a₀.copy (expPoint t w)) e).val i j)
    (v := fun w => ((a₀.finer l).copy (E.center (expPoint t w)) e).val i j)
    (lt_min ps ps') ?_ ?_ ?_ (b.trans_lt (lt_min a a'))
  · intro w hw
    exact (((baseReg' _ ((pull_norm a₀ w).trans_lt (lt_min_iff.mp hw).2)).1 e i j).comp w
      (pulled a₀).contDiff.contDiffAt)
  · intro w hw
    exact (baseReg₀ w (lt_min_iff.mp hw).1).1 ((a₀.finer l).project e.1,e.2) i j
  filter_upwards [h] with w h₁
  rw [h₁]

include baseReg fullReg in
theorem diagonal_extend
    (h : ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ x,
      localOp E' t (pulled a₀ u) (a₀.diagonalMap l x) = a₀.diagonalMap l (localOp E t u x))
    (b : ‖u‖ ≤ c) (x) :
    localOp E' t (pulled a₀ u) (a₀.diagonalMap l x) = a₀.diagonalMap l (localOp E t u x) := by
  obtain ⟨s₀,ps,a,baseReg₀⟩ := baseReg
  obtain ⟨s',ps',a',baseReg'⟩ := fullReg
  ext i j
  refine continue_real
    (u := fun w => localOp E' t (pulled a₀ w) (a₀.diagonalMap l x) i j)
    (v := fun w => localOp E t w x (a₀.slot i) j)
    (lt_min ps ps') ?_ ?_ ?_ (b.trans_lt (lt_min a a'))
  · intro w hw
    exact (smooth_value (baseReg' _ ((pull_norm a₀ w).trans_lt (lt_min_iff.mp hw).2)).2.1
      _ i j).comp w (pulled a₀).contDiff.contDiffAt
  · exact fun w hw => smooth_value (baseReg₀ w (lt_min_iff.mp hw).1).2.1 _ _ _
  filter_upwards [h] with w h₁
  rw [h₁]
  rfl

include fullReg in
theorem perm_extend (g : Translation a₀)
    (h : ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ x,
      localOp E' t (pulled a₀ u) (g.permute l x) = g.permute l (localOp E' t (pulled a₀ u) x))
    (b : ‖u‖ ≤ c) (x) :
    localOp E' t (pulled a₀ u) (g.permute l x) = g.permute l (localOp E' t (pulled a₀ u) x) := by
  obtain ⟨s',ps',a',baseReg'⟩ := fullReg
  ext i j
  have sm (x : Space2 l N) (i : Free l N) (w : AngleSlot M → ℝ) (hw : ‖w‖ < s') :
      ContDiffAt ℝ ω (fun v => localOp E' t (pulled a₀ v) x i j) w :=
    (smooth_value (baseReg' _ ((pull_norm a₀ w).trans_lt hw)).2.1 x i j).comp w
      (pulled a₀).contDiff.contDiffAt
  refine continue_real ps' (sm (g.permute l x) i) (sm x (g.alias l i)) ?_ (b.trans_lt a')
  filter_upwards [h] with w h₁
  rw [h₁]
  rfl

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
