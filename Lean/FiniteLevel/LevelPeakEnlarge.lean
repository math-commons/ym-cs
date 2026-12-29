import LevelPeakStationary
/-!
# Increasing the common radius and lowering all mesh thresholds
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

lemma frame_shrink (z : FrameRule M b L h₀) (large : L ≤ L₀) (sm : t ≤ h₀) :
    FrameRule M b L₀ t :=
  fun h hh low wide => z h hh (low.trans sm) (fun i => large.trans (wide i))

lemma peak_shrink (z : PeakRule D b L B h₀) (large : L ≤ L₀) (sm : t ≤ h₀) :
    PeakRule D b L₀ B t := by
  intro h hh low wide U o i cap link peak
  obtain ⟨W,C₁,ed,gain⟩ := z h hh (low.trans sm) (fun j => large.trans (wide j)) U o i
    cap link peak
  exact ⟨W,C₁,ed.relax hh large le_rfl le_rfl,gain⟩

def patchPeriod (r L : ℝ) := ⌈L/patchStep r⌉₊

theorem patch_wide (hr : 0 < r) (tall : Tall (patchPeriod r L) M) :
    Wide M (patchStep r) L := by
  have hp : 0 < patchStep r := by unfold patchStep meshMin; positivity
  intro i
  exact (div_le_iff₀ hp).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr (tall i)))

def FrameEstimate (b : ℝ) :=
  ∃ L h₀, 0 < h₀ ∧ ∀ M : Shape, FrameRule M b L h₀

def MovesAt (P : Plan l 1) (L t u r : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n : ℕ},
    Tall (patchPeriod r L) M → P.Has n M β C A G →
    OneMove (bandSet M u r) (peakSize (patchStep r) L) t (patchPrize r) (actionAt P n β A G)

#print axioms frame_shrink
#print axioms peak_shrink
#print axioms patch_wide

end YMCS.Level.PureGuard
