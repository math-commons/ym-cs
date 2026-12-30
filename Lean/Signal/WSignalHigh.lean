import WSignalThrough
/-!
# The physical displacements have exactly the high velocities in the Schur test
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

namespace Signal
open Slot YMCS.Curvature.Block
open YMCS.Ward.Path YMCS.HighForm.Series
open Combined.Axial
open scoped RealInnerProductSpace ContDiff
open ScoreRows Propagation.Assembly
variable {M : Shape} {l : ℕ+} {β τ : ℝ}
variable {C : Schur.Cov (fine l M)} {A P : Field (fine l M) → ℝ}
variable {B : Branch l M β τ A} {E : Branch l M β τ P}
variable {t c ε δ m H R K : ℝ} {U : Comparison.Window l M} {s₁ s₂ : Scale l m H}
    (motion : Move s₁ s₂ R K t c ε δ B E U)

lemma tip (Z₀ : CoreForm E t 0) (v : Space2 l M) (ε : ℝ)
    (e : Site (fine l M) × Axis) :
    asSpace (offsetAt Z₀ ε v) e = (ε • edgeRow Z₀ e v.ofLp).ofLp := by
  funext c
  simp only [asSpace,offsetAt,filled,fill,edgeRow]
  split
  · simp
  simp [unscaled,Slice.offset]

lemma high_velocity (Z₀ : CoreForm E t 0) (v : Space2 l M) (ε : ℝ) :
    atIdentity (fun s : ℝ => displaced Z₀ ε (s • v.ofLp))
      (vel (asSpace (offsetAt Z₀ ε v))) := by
  intro e
  rw [vel,tip]
  simp_rw [link_value,map_smul,smul_comm ε]
  exact Colour.move_jet _

#print axioms tip
#print axioms high_velocity
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
