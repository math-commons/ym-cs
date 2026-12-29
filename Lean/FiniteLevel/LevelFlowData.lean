import PeakCurrentUnits
import LevelPeakEnd
/-!
# All peak estimates for one stationary action from a common first variation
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

def stencilCost (b B C₀ : ℝ) := max (max 1 b) (max B C₀)

theorem stencil_bounds (b B C₀ : ℝ) :
    1 ≤ stencilCost b B C₀ ∧ b ≤ stencilCost b B C₀ ∧
      B ≤ stencilCost b B C₀ ∧ C₀ ≤ (stencilCost b B C₀)^2 := by
  unfold stencilCost
  have p : 1 ≤ max (max 1 b) (max B C₀) := (le_max_left _ _).trans (le_max_left _ _)
  have e : C₀ ≤ max (max 1 b) (max B C₀) := (le_max_right _ _).trans (le_max_right _ _)
  exact ⟨p,(le_max_right _ _).trans (le_max_left _ _),
    (le_max_left _ _).trans (le_max_right _ _),e.trans (by nlinarith only [p])⟩

theorem data_small (hr : 0 < r) (m : ℝ) :
    ∃ h₀, 0 < h₀ ∧ ∀ h, 0 < h → h ≤ h₀ →
      h ≤ 1 ∧ m*h ≤ 1/4 ∧ 20*(m*h) ≤ r := by
  have hp := smallRatio_pos (lt_min zero_lt_one hr) (20*m)
  refine ⟨min 1 _,lt_min zero_lt_one hp,?_⟩
  intro h hh sm
  obtain ⟨u₁,u₂⟩ := le_min_iff.mp sm
  have y := smallRatio_pay hh u₂
  refine ⟨u₁,?_,?_⟩
  · linarith only [y,min_le_left 1 r]
  linarith only [y,min_le_right 1 r,hr]

#print axioms stencil_bounds
#print axioms data_small

end YMCS.Level.PureGuard
