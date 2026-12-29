import LevelVaryOrbit
/-!
# A common frame for a whole neighborhood of a proposed repair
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
variable {L : Finset (Site M × Axis)}
variable {u v : Space M} {δ q : ℝ} {F : Field M → ℝ} {G : Dens M}
  {P : Plan l 1} {n m : ℕ}
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}

/-- Vary the competitor inside a product neighborhood, keeping one frame. -/
def RoomFor (h y ε z : ℝ) := ∀ {M : Shape} {U W : Field M}
    {L : Finset (Site M × Axis)} {g : Frames M} {u : Space M},
    ‖u‖ ≤ h/2 → lift u = rotate g W → (∀ i ∉ L, W i = U i) →
    ∀ V, (∀ i ∉ L, V i = U i) → (∀ i ∈ L, defect (V i * (W i)⁻¹) ≤ z^2) →
      ∃ v : Space M, ‖v‖ ≤ h ∧ lift v = rotate g V ∧ ‖v-u‖ ≤ ε*y ∧ ∀ i ∉ L, v i = u i

theorem Interior.sparse (f : Interior P a h) (he : 0 < ε) :
    ∃ z, 0 < z ∧ z ≤ 1 ∧ RoomFor h P.y ε z := by
  obtain ⟨q,st,c⟩ := f.regular
  have pos := f.pos
  have hy := P.core.width
  obtain ⟨η,k,b⟩ := st _ (lt_min (half_pos pos) (mul_pos he hy))
  let z := min (η/4) 1
  have p : 0 < z := by unfold z; positivity
  refine ⟨z,p,min_le_right _ _,?_⟩
  intro M U W L g u hu hw fixed V off near
  have small : Small q (rotate g W) := by
    rw [← hw]; exact c (hu.trans (half_le_self pos.le))
  have d : ∀ i, op.d (rotate g V i) (rotate g W i) < η := by
    intro i
    rw [frame_d]
    by_cases j : i ∈ L
    · exact (defect_ball p (near i j)).trans_lt
        (by linarith only [k,show z ≤ η/4 from min_le_left _ _])
    rw [off i j,fixed i j,op.zero]
    exact k
  obtain ⟨t,e⟩ := b small d
  rw [← hw,inverse_coords,lt_min_iff] at t
  refine ⟨_,(norm_le_norm_sub_add _ u).trans
    ((add_le_add t.1.le hu).trans_eq (add_halves h)),e,t.2.le,?_⟩
  intro i j
  have eq : rotate g V i = rotate g W i := by unfold rotate; rw [off i j,fixed i j]
  calc
    _ = coord (rotate g W) i := congrArg Angular.get eq
    _ = _ := by rw [← hw,inverse_coords]

#print axioms Interior.sparse

end YMCS.Level.PureGuard
