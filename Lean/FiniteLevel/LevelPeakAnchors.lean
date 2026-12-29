import LevelPeakUniform
import LevelTentTrial
import LevelTentTests
/-!
# Deriving all inner moves directly from the recorded mesh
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
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

variable {w ξ : ℝ}

variable {L₀ : ℝ}

namespace Tent

def Corrections (P : Plan l 1) (ht : 0 < t) (J ρ h : ℝ) (k n : ℕ) (X : ℕ → Record) :=
  ∀ i, 0 < i → i ≤ n →
    ∃ (C : Schur.Cov (X i).shape) (A : Field (X i).shape → ℝ) (G : Dens (X i).shape),
      P.Has i (X i).shape (X i).coupling C A G ∧
      LocalCorrection ht J ρ h (X i).coupling k (X i).law (candidate i P.t (X i).coupling A G)

def patchCount (r L : ℝ) := peakSize (patchStep r) L

theorem Corrections.anchors (co : Corrections P ht J ρ h k n X)
    (moves : MovesAt P L h u₀ r) (size₀ : patchPeriod r L ≤ γ.scheme.H)
    {I₁ : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I₁ X) :
    Anchors P ht J ρ h u₀ r (patchCount r L) k (patchPrize r) n X := by
  intro i hi stop
  obtain ⟨C,A,G,old,part⟩ := co i hi stop
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have mesh := f.2.2.mesh (S:=γ.scheme) rfl last stop
  have tall : Tall (patchPeriod r L) (X i).shape := by
    rw [mesh.1]
    exact tall_site size₀ _ _
  exact ⟨C,A,G,old,part,fun _ => moves tall old⟩

#print axioms Corrections.anchors
end Tent

end YMCS.Level.PureGuard
