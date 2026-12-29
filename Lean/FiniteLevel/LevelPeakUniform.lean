import LevelPeakEnlarge
/-!
# Stationary estimates give a uniform patch at each lower collar threshold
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

theorem StationaryEstimates.moves (law : StationaryEstimates P b K c)
    (frames : FrameEstimate b) (hb : 0 < b) (hk : 0 ≤ K) (hc : 0 < c)
    (hl : 2 ≤ l.val) (sm : Gentle l 1) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℝ, 0 < t → ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ u, 0 < u → u ≤ u₀ → ∀ r, 0 < r → MovesAt P L t u r := by
  obtain ⟨L₁,B,h₁,large,bound,p₁,work⟩ := law.peaks hb hk hc hl sm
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
  intro u hu low r hr₀ M β C A G n tall old
  have frame := frame_shrink (gauge M) (le_max_right L₁ _)
    (show d ≤ h₂ from (min_le_right _ _).trans (min_le_left _ _))
  have drop := peak_shrink (work old) (le_max_left _ L₂) (show d ≤ h₁ from min_le_left _ _)
  exact patch_move (actionAt_law old) frame drop chart ht₀ hr₀ hu high bound
    pos (by linarith only [low]) (patch_wide hr₀ tall)

theorem patchPrize_pos (hr : 0 < r) : 0 < patchPrize r := by
  unfold patchPrize
  positivity

#print axioms StationaryEstimates.moves
#print axioms patchPrize_pos

end YMCS.Level.PureGuard
