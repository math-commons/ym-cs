import WSignalDates
/-!
# Half-period spatial shift separates every sampled pair before and after lattice rounding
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

lemma midway (L : ℕ) [NeZero L] :
    (((L/2:ℕ):ZMod L)).valMinAbs.natAbs = L/2 := by
  have z := small_axis (L/2) (show 2*(L/2) ≤ L by omega) (Nat.zero_le _)
    le_rfl (0:ZMod L)
  simpa [width1] using z

lemma up_to_eighth (L : ℕ) (d : θ < 1/4) {j : ℕ} (g : j < θ*L/4) :
    j ≤ L / 8 := by
  have t : (8:ℝ)*j ≤ L := by
    linarith only [g,mul_le_mul_of_nonneg_right d.le (Nat.cast_nonneg (α:=ℝ) L),
      Nat.cast_nonneg (α:=ℝ) L]
  have h : 8*j ≤ L := by exact_mod_cast t
  omega

lemma antipode [NeZero L] (x y : ZMod L)
    (h : x.val ≤ L/8) (e : y.val ≤ L/8) (m : 8*a ≤ L) :
    L/8+a ≤ (-(x-y+↑(L/2:ℕ))).valMinAbs.natAbs := by
  have g := small_axis (L/8) (show 2*(L/8) ≤ L by omega) h e 0
  simp only [ZMod.natCast_zmod_val,zero_add,width1] at g
  let z := x-y+↑(L/2:ℕ)
  have t := (ZMod.natAbs_valMinAbs_add_le z (y-x)).trans (Int.natAbs_add_le _ _)
  rw [show z+(y-x)=↑(L/2:ℕ) by unfold z; abel,midway,g] at t
  rw [ZMod.natAbs_valMinAbs_neg]
  change L/8+a ≤ z.valMinAbs.natAbs
  omega

#print axioms midway
#print axioms up_to_eighth
#print axioms antipode
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
