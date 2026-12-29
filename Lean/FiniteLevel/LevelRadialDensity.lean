import LevelTailLimit
import LevelFlowFinal
/-!
# A uniform angular disk reads the actual normalized orbit action at every stage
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
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
open YMCS.Peak.Lattice
variable {U V W Y : Field M} {C : Schur.Cov M} {A : Field M → ℝ} {G H : Dens M}
  {P : Plan l 1} {n : ℕ} {D : Field M → ℝ} {u v : Space M} {d : ℝ}
open YMCS.AnalyticHistory
open Slice.Continuation.Combined.Axial
def Reads (D : Field M → ℝ) (H : Dens M) (y h : ℝ) :=
  ∀ u : Space M, ‖u‖ ≤ h → chartSum y H u = (D (lift u):ℂ)

theorem reads_all (P : Plan l 1) :
    ∃ h, 0 < h ∧ h ≤ P.y/2 ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov M} {A : Field M → ℝ} {G : Dens M} {n : ℕ},
      P.Has n M β C A G →
      ∃ H, pays P.core.rate.le P.L H ∧ Reads (actionAt P n β A G) H P.y h := by
  obtain ⟨h,hp,f⟩ := inside P.core.pos
  refine ⟨min h (P.y/2),lt_min hp (half_pos P.core.width),min_le_right _ _,?_⟩
  intro M β C A G n old
  obtain ⟨H,g,z⟩ := paid_chart P.core.rate P.core.width (P.core.disk old).disk
  refine ⟨H,g,?_⟩
  intro u hu
  obtain ⟨low,sm⟩ := le_min_iff.mp hu
  have e : Small P.q (rotate 1 (lift u)) := by rw [neutral]; exact f low
  rw [z u sm,actionAt,read_orbit (fixed_pairs P.core old) e,neutral]

#print axioms reads_all

end Higher

end YMCS.Level.PureGuard
