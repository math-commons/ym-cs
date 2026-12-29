import LevelRadialApply
/-!
# The actual stationary current estimate on every rooted chart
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
theorem root_all (P : Plan l 1) : RootCurrent P := by
  obtain ⟨K,hk,prices⟩ := fourth_price zero_lt_one
  obtain ⟨h,hp,sm,read⟩ := reads_all P
  obtain ⟨δ,hδ,room⟩ := angle_room hp 150
  refine ⟨min (1/300) δ,2652003600*K+max 0 (charge P.s P.y P.L),
    by positivity,by positivity,?_⟩
  intro M β C A G n old r hr low
  obtain ⟨H,g,z⟩ := read old
  obtain ⟨sm₁,sm₂⟩ := le_min_iff.mp low
  have q := apply_remainder old z P.core.width sm P.core.rate P.core.cost g room hr sm₁ sm₂
  exact q.root (prices (data (Route.ends P.hr P.hw old).1).1) hk hr sm₁

#print axioms root_all

end Higher

end YMCS.Level.PureGuard
