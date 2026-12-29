import LevelTailMonomial
/-!
# Split the spatial weight between the affected link and the occupied angular slots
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
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
def WindowSize (u : Config M) (o : Site M) (a b : ℝ) :=
  ∀ i, ‖u i‖^2 ≤ exp (a/2 * dist (locate o) (fineMark M i))*b

structure Change (u v : Config M) (o : Site M) (a b ε : ℝ) : Prop where
  left : ∀ i, ‖u i‖ ≤ 1/2
  right : ∀ i, ‖v i‖ ≤ 1/2
  vary : ∀ i, ‖u i - v i‖ ≤ ε
  off : ∀ i : AngleSlot M, i.1.1 ≠ o → u i = v i
  first : WindowSize u o a b
  second : WindowSize v o a b

def chargeAt (x o : Site M) (ha : 0 < a) (m : AngleSlot M →₀ ℕ) :=
  exp (-(a/2)*dist (locate x) (locate o)) * (w (fineMark M) ha.le {locate x}).val m

lemma WindowSize.bound (z : WindowSize u o a b) (ha : 0 < a) (hb : 0 ≤ b)
    (x : Site M) {j : AngleSlot M} (hj : j ∈ m.support) (h : j.1.1 = o)
    (i : AngleSlot M) (hi : i ∈ m.support) :
    ‖u i‖ ≤ √(chargeAt x o ha m*b) := by
  let S := ({locate x} : Set _) ∪ fineMark M '' (m.support : Set _)
  have inside : locate o ∈ S := Or.inr ⟨j,hj,by rw [fineMark,h]⟩
  have other : fineMark M i ∈ S := Or.inr ⟨i,hi,rfl⟩
  have root : locate x ∈ S := Or.inl rfl
  have e := Metric.dist_le_diam_of_mem (Set.toFinite S).isBounded inside other
  have f := Metric.dist_le_diam_of_mem (Set.toFinite S).isBounded root inside
  refine Real.le_sqrt_of_sq_le ((z i).trans (mul_le_mul_of_nonneg_right ?_ hb))
  simp only [chargeAt,w,← Real.exp_add]
  apply exp_le_exp.mpr
  unfold S at e f
  linarith only [mul_le_mul_of_nonneg_left e ha.le,mul_le_mul_of_nonneg_left f ha.le]

#print axioms WindowSize.bound

end Higher

end YMCS.Level.PureGuard
