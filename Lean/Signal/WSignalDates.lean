import WSignalPositions
/-!
# Exact signed temporal delay and spatial displacement after simultaneous translation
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
open YMCS.Torus.Bridge YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
variable {θ : ℝ}
open YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
  YMCS.Torus.WilsonLoop.Time.Separation
variable {N : Shape} {f : Bump}
open YMCS.Torus.WilsonLoop.Profile YMCS.Marked YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open PairSum LatticePaths
variable {a k L : ℕ} {β A B : ℝ} {Q : Site N → Site N → ℝ}
  (p : PairTest N β k a θ A B Q)

lemma short_span (h : 0 < θ) (l : θ < 1/4) (L : ℕ) :
    2 * (Momentum.length L θ - 1) ≤ L := by
  rw [Momentum.length,Nat.add_sub_cancel]
  have q := Nat.floor_le (show 0 ≤ θ*L/4 by positivity)
  have y : (2:ℝ)*⌊θ*L/4⌋₊ ≤ L := by
    linarith only [mul_le_mul_of_nonneg_right l.le (Nat.cast_nonneg (α:=ℝ) L),q,
      Nat.cast_nonneg (α:=ℝ) L]
  exact_mod_cast y

variable (o : Site N) (i j : Fin (Momentum.length (N 2).val θ)) (x y : Plane.Base N)

lemma base_diff :
    Time.Separation.base (o+ground (N:=N) (θ:=θ) (i,x))-Time.Separation.base (o+ground (N:=N) (θ:=θ) (j,y)) = x-y := by
  apply Prod.ext
  · exact add_sub_add_left_eq_sub x.1 y.1 (o 0)
  exact add_sub_add_left_eq_sub x.2 y.2 (o 1)

lemma date_diff :
    (o+ground (N:=N) (θ:=θ) (i,x)) 2 - (o+ground (N:=N) (θ:=θ) (j,y)) 2 =
      ((i.val-j.val:ℤ):ZMod (N 2).val) := by
  rw [Int.cast_sub,Int.cast_natCast,Int.cast_natCast]
  exact add_sub_add_left_eq_sub _ _ (o 2)

lemma date_gap (h : 0 < θ) (l : θ < 1/4) :
    2*delay i j ≤ (N 2).val ∧
      delay i j ≤ ((o+ground (N:=N) (θ:=θ) (j,y)) 2 - (o+ground (N:=N) (θ:=θ) (i,x)) 2).valMinAbs.natAbs := by
  have a := short_span h l (N 2).val
  refine ⟨by unfold delay; omega,?_⟩
  exact (small_axis _ a (show i.val ≤ _ by omega) (show j.val ≤ _ by omega) (o 2)).ge

#print axioms short_span
#print axioms base_diff
#print axioms date_diff
#print axioms date_gap
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
