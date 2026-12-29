import LevelFlowRule
/-!
# One common patch and prize across all actions satisfying the stencil test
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
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Peak.Lattice
variable {o x : Site M} {i j : Axis} {e : Site M × Axis}
  {L B C₀ t₀ h₀ m d : ℝ} {S : Set (Field M)}
open YMCS.Peak.Shift
variable {L₀ Q : ℝ}

theorem move_from_stencil (hr : 0 < r) (ht : 0 < t) (hk : 0 ≤ K) (hj : 0 ≤ J)
    (hc : 0 < c) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ s : ℝ, 0 < s → ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ u, 0 < u → u ≤ u₀ → ∀ v, 0 < v → ∀ {M : Shape} {D : Field M → ℝ},
      Tall (patchPeriod v L) M → OrbitLaw D → ChartFloor D t c → Stencil D K r J →
      OneMove (bandSet M u v) (peakSize (patchStep v) L) s (patchPrize v) D := by
  obtain ⟨b,hb,frames⟩ := frame_estimate
  obtain ⟨L₁,B,h₁,large,bound,p₁,work⟩ := peak_from_stencil hr ht hk hj hb hc
  obtain ⟨L₂,h₂,p₂,gauge⟩ := frames
  have high : 1 ≤ max L₁ L₂ := large.trans (le_max_left _ _)
  refine ⟨max L₁ L₂,high,?_⟩
  intro t ht₀
  obtain ⟨h₃,p₃,room⟩ := angle_room (half_pos ht₀) B
  let d := min h₁ (min h₂ h₃)
  have pos : 0 < d := by unfold d; positivity
  have chart : AngleRoom B (t/2) d :=
    fun hh small => room hh (small.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨d^2/4,by positivity,?_⟩
  intro u hu low r hr₀ M D tall law floor₀ z
  have frame := frame_shrink (gauge M) (le_max_right L₁ _)
    (show d ≤ h₂ from (min_le_right _ _).trans (min_le_left _ _))
  have drop := peak_shrink (work floor₀ z) (le_max_left _ L₂) (show d ≤ h₁ from min_le_left _ _)
  exact patch_move law frame drop chart ht₀ hr₀ hu high bound
    pos (by linarith only [low]) (patch_wide hr₀ tall)

#print axioms move_from_stencil

end YMCS.Level.PureGuard
