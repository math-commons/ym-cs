import LevelVaryDescent
import LevelMomentPure
import PeakForceDescent
/-!
# The maximizing marked place bounds both orientations of every plaquette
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

def height (U : Field M) (e : Site M × Axis) :=
  op.d (Torus.face U e.1 (e.2+1) (e.2+2)) 1

lemma height_sq (U : Field M) (e : Site M × Axis) :
    height U e ^ 2 = 2 * SiteCut.mark true e U :=
  wilson_norm (Torus.face U e.1 (e.2+1) (e.2+2))

lemma same_reverse (U : Field M) (x : Site M) (i j : Axis) :
    op.d (Torus.face U x i j) 1 = op.d (Torus.face U x j i) 1 := by
  rw [face_paths,face_paths]
  exact norm_sub_rev _ _

theorem top_height (a₀ : U ∈ Patch.top e) (x : Site M) (i j : Axis) :
    op.d (Torus.face U x i j) 1 ≤ height U e := by
  refine all_cyclic (fun i j => op.d (Torus.face U x i j) 1) (same_reverse U x) ?_
    (norm_nonneg _) ?_ i j
  · intro z
    rw [face_paths,op.zero]
  intro z
  change height U (x,z) ≤ _
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    change height U (x,z)^2 ≤ height U e^2
    rw [height_sq,height_sq]
    exact mul_le_mul_of_nonneg_left (a₀ (x,z)) (by norm_num))

#print axioms height_sq
#print axioms same_reverse
#print axioms top_height

end YMCS.Level.PureGuard
