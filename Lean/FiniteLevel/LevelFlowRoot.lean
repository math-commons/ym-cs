import LevelFlowWide
import PeakFrameLocal
/-!
# Only one change in the frame rooted at its fresh link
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

def RootCurrent (P : Plan l 1) :=
  ∃ R J, 0 < R ∧ 0 ≤ J ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n : ℕ},
      P.Has n M β C A G → ∀ r, 0 < r → r ≤ R →
        RootLaw (plaquettePaths C) (actionAt P n β A G) r J

theorem RootCurrent.wide (z : RootCurrent P) : WideCurrent P := by
  obtain ⟨R,J,hr,hj,all⟩ := z
  refine ⟨min R (1/16),3*J,by positivity,by positivity,?_⟩
  intro M β C A G n old r p sm wide
  obtain ⟨low,k⟩ := le_min_iff.mp sm
  exact (all old r p low).current_at (actionAt_law old) p k wide

#print axioms RootCurrent.wide

end YMCS.Level.PureGuard
