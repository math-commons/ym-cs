import LevelPeakMove
/-!
# Local estimates sufficient for the stationary comparison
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

def PeakEstimates (D : Field M → ℝ) (b K c L B C₀ J m h₀ : ℝ) :=
  ∀ h, 0 < h → h ≤ h₀ → Wide M h L → ∀ (U : Field M) (o : Site M) (i : Axis),
    Cap U h → LinkCap U h b → Attains U h o i →
    ∃ (T : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)) (paths : Axis → List (Tap Axis)),
      SymmetricForm T h ∧ YMCS.Peak.Lattice.Matched T paths K ∧ PositiveExact T h c ∧
      Compares T o h L B C₀ J 1 D ∧ Compares T o h L B C₀ J U D ∧
      Response o h L m U (liftKernel paths U (dual U h)) D

def StationaryEstimates (P : Plan l 1) (b K c : ℝ) :=
  ∀ L B C₀, 1 ≤ L → b+2 ≤ B → 5 ≤ C₀ →
    ∃ J m h₀ : ℝ, 0 < h₀ ∧
      ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n : ℕ},
      P.Has n M β C A G → PeakEstimates (actionAt P n β A G) b K c L B C₀ J m h₀

theorem floor_for (floor₀ : Coercive P t q) (old : P.Has n M β C A G)
    (room : AngleRoom B t h₀) (hh : 0 < h) (sm : h ≤ h₀) (o : Site M) (L C₀ : ℝ) :
    LocalFloor o h L B C₀ q (actionAt P n β A G) := by
  intro W ed
  obtain ⟨a₀,read⟩ := room hh sm W ed.links
  rw [(floor₀ old).1,sub_zero]
  exact (floor₀ old).2 W (tube_small a₀ read)

#print axioms floor_for

end YMCS.Level.PureGuard
