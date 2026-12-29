import LevelFlowMove
/-!
# Unconditional localized descent for the bare Wilson energy on wide periodic grids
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

lemma wilson_floor (M : Shape) : ChartFloor (@Torus.energy M) 1 1 := by
  have z : Torus.energy (1:Field M) = 0 := by
    norm_num [Torus.energy,Torus.face,show (1:SU).val = 1 from rfl]
  intro U _
  rw [z,sub_zero,one_mul]

theorem wilson_move :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ s : ℝ, 0 < s → ∃ u₀ : ℝ, 0 < u₀ ∧
      ∀ u, 0 < u → u ≤ u₀ → ∀ v, 0 < v → ∀ {M : Shape},
      Tall (patchPeriod v L) M →
      OneMove (bandSet M u v) (peakSize (patchStep v) L) s (patchPrize v) Torus.energy := by
  obtain ⟨L,hl,go⟩ := move_from_stencil zero_lt_one zero_lt_one (K:=0) le_rfl
    (show (0:ℝ) ≤ 5304 by norm_num) zero_lt_one
  refine ⟨L,hl,?_⟩
  intro s hs
  obtain ⟨u₀,p,all⟩ := go s hs
  refine ⟨u₀,p,?_⟩
  intro u hu low v hv M tall
  exact all u hu low v hv tall (fun g U => energy_rotated g U) (wilson_floor M)
    ⟨LinearMap.id,trivialPaths,(bare_data M).symmetric,bare_matched M,bare_current M⟩

#print axioms wilson_floor
#print axioms wilson_move

end YMCS.Level.PureGuard
