import LoopStepNarrowChart
/-!
# The same pure center and high operator across different chart radii
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Step
open Reference Vacuum.Forest

namespace Canonical
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open Comparison Comparison.Window
open YMCS.HighForm
open Combined Combined.Axial Combined.Axial.RegularCover
open Forest.Repeated
open YMCS.AnalyticHistory YMCS.SeriesGradient Angular
open ScoreRows ScoreRows.Propagation ScoreRows.Propagation.Assembly
open ScoreRows.Propagation.Assembly.Moving

variable {l : ℕ+} {M : Shape} {β τ t c ε δ b η γ D : ℝ}
    {A A' P P' : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {B' : Branch l M β τ A'}
    {E : Branch l M β τ P} {E' : Branch l M β τ P'}
    {J J' : Laws (fine l M)} {W W' : Comparison.Window l M}
    {u : AngleSlot M → ℝ} {hs : 0 ≤ heat τ ε}

variable {t' c' δ' : ℝ}

namespace Nested
variable (d : Nested t c t' c')
include d

theorem centers (a : SmoothBranch E t c) (a' : SmoothBranch E' t' c')
    (h : E.center =ᶠ[𝓝 1] E'.center) (b : ‖u‖ ≤ c) :
    E.center (expPoint t u) = E'.center (expPoint t u) := by
  obtain ⟨s,_,x,g⟩ := a
  obtain ⟨s',_,x',g'⟩ := a'
  obtain ⟨r,k,f⟩ := d.domain (M:=M) x x'
  rw [← d.exp u]
  conv_lhs => rw [d.exp]
  funext e
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  refine continue_real (u := fun w => (E.center (expPoint t w) e).val i j)
    (v := fun w => (E'.center (expPoint t' (scaleTo t t' w)) e).val i j)
    (d.open_box.trans k)
    (fun w z => (g w (f w z).1).1 e i j)
    (fun w z => ((g' _ (f w z).2).1 e i j).comp w (scaleTo t t').contDiff.contDiffAt)
    ?_ (b.trans_lt k)
  filter_upwards [(exp_tends M t).eventually h] with w j
  rw [d.exp,j]

theorem ops_germ (a : SmoothBranch E t c) (a' : SmoothBranch E' t' c')
    (v : Continuation.Returns E W t c ε δ) (v' : Continuation.Returns E' W' t' c' ε δ')
    (q : P =ᶠ[𝓝 1] P') (h : E.center =ᶠ[𝓝 1] E'.center) :
    ∀ᶠ u in 𝓝 0, localOp E t u = localOp E' t' (scaleTo t t' u) := by
  have g := exp_tends M t
  have m : ∀ᶠ u in 𝓝 (0:AngleSlot M → ℝ), ‖u‖ ≤ c :=
    continuous_norm.continuousAt.eventually (ge_mem_nhds (by simpa using d.open_box))
  have y : normalizedAction β P =ᶠ[𝓝 1] normalizedAction β P' := by
    filter_upwards [q] with V e
    rw [normalizedAction,normalizedAction,e]
  filter_upwards [m,g.eventually h,((center_tends E).comp g).eventually y.eventually_nhds]
    with w b e k
  have r := actual_op a' v' (d.inside b)
  rw [d.exp,← e] at r
  exact equal_ops (actual_op a v b) r k

theorem ops (a : SmoothBranch E t c) (a' : SmoothBranch E' t' c')
    (h : ∀ᶠ u in 𝓝 0, localOp E t u = localOp E' t' (scaleTo t t' u)) (b : ‖u‖ ≤ c) :
    localOp E t u = localOp E' t' (scaleTo t t' u) := by
  obtain ⟨s,_,x,g⟩ := a
  obtain ⟨s',_,x',g'⟩ := a'
  obtain ⟨r,k,f⟩ := d.domain (M:=M) x x'
  ext X i j
  refine continue_real (u := fun w => localOp E t w X i j)
    (v := fun w => localOp E' t' (scaleTo t t' w) X i j)
    (d.open_box.trans k) (fun w z => smooth_value (g w (f w z).1).2.1 _ _ _)
    (fun w z => (smooth_value (g' _ (f w z).2).2.1 X i j).comp w
      (scaleTo t t').contDiff.contDiffAt) ?_ (b.trans_lt k)
  filter_upwards [h] with w z
  rw [z]

end Nested
end Canonical

end Step

#print axioms Step.Canonical.Nested.centers
#print axioms Step.Canonical.Nested.ops_germ
#print axioms Step.Canonical.Nested.ops

end YMCS.Torus.WilsonLoop.Time
