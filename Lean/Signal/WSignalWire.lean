import WSignalNeutral
/-!
# Longitudinal cutoff costs no action for a horizontal trial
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
open YMCS.Curvature.Block
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open LatticePaths
variable {L : ℕ+} {l : ℕ+} {τ β₀ : ℝ}
    {X Y : Fields (Torus.cube L)} (y : Site (Torus.cube L)) (j k : Axis) (a b : ℕ)

variable (f : Fourier.Point L → ℝ)

def horizontal (f : Fourier.Point L → ℝ) : Fields (Torus.cube L) :=
  fun c z s => if c = 0 ∧ s = 0 then f z else 0

def diff (f : Fourier.Point L → ℝ) (y : Fourier.Point L) (j : Axis) :=
  f (Torus.step y j) - f y

def work (f : Fourier.Point L → ℝ) :=
  ∑ y, ((diff f y 1)^2 + (diff f y 2)^2)

lemma simple_faces (y : Fourier.Point L) :
    (∑ j, ∑ k, Fourier.face (horizontal f 0) y j k * Fourier.face (horizontal f 0) y j k) =
      2 * ((diff f y 1)^2 + (diff f y 2)^2) := by
  norm_num [Axis,Fin.sum_univ_succ,Fourier.face,horizontal,diff,Torus.step,Fourier.stepVec]
  ring_nf
  rfl

lemma horizontal_work : Fourier.form (L:=L) (horizontal f) (horizontal f) = work f := by
  rw [Fourier.form,sum_eq_single (0:Fourier.Color)]
  · rw [Fourier.energy]
    simp_rw [simple_faces]
    rw [← mul_sum,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    rfl
  · intro i _ h
    have b : i ≠ 0 := h
    simp [Fourier.energy,Fourier.face,horizontal,b]
  simp

theorem horizontal_energy (l : ℕ+) (τ : ℝ) (u : 0 ≤ β₀) :
    q l τ 0 (Torus.cube L) β₀ (horizontal f) (horizontal f) = β₀ * work f := by
  rw [q,code,bare_diagonal u,horizontal_work]

#print axioms simple_faces
#print axioms horizontal_work
#print axioms horizontal_energy
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
