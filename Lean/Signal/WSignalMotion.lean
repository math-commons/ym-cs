import WSignalAngular
/-!
# The accepted center has the pure Schur velocity along a general fine source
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

variable {V : ℝ → Field M} {x : Fields M} (h : atIdentity V (vel (asSpace x)))

include motion h in
lemma center_move (old : Solved τ (fine l M) β C A) (ht : 0 < τ) :
    atIdentity (fun s => E.center (V s)) (vel (asSpace (lowLift B x))) := by
  obtain ⟨o,r,m,_⟩ := Slice.data old
  have d := (stationary_branch B r o ht m).1.differentiableAt (by simp)
  let y (s : ℝ) := Vacuum.coord (V s)
  have zero : y 0 = 0 := by rw [show y 0 = Vacuum.coord (V 0) from rfl,zero_of_jet h,Vacuum.Germ.coord_one]
  have a : HasFDerivAt (Slice.selected B) (Slice.response B) (y 0) := by
    rw [zero]
    exact d.hasFDerivAt
  have b : HasDerivAt y (asSpace x) 0 := coord_jet h
  have g := filled_jet (g:=fun s => Slice.selected B (y s)) (by rw [zero,selected_zero])
    (a.comp_hasDerivAt 0 b)
  have lim : Tendsto y (𝓝 0) (𝓝 0) := by simpa [zero] using b.continuousAt.tendsto
  have e : ∀ᶠ s in 𝓝 (0:ℝ), Slice.rawPoint (Slice.selected B (y s)) = E.center (V s) := by
    filter_upwards [lim.eventually (selected_point B), (identity_limit h).eventually recover_near,
      (identity_limit h).eventually (germs motion).2] with s r l k
    rw [r,k]
    unfold y
    rw [l]
  intro j
  refine ⟨?_,fun i k => ((g j).2 i k).congr_of_eventuallyEq ?_⟩
  · simpa only [e.self_of_nhds] using (g j).1
  filter_upwards [e] with s g using by rw [g]

#print axioms center_move
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
