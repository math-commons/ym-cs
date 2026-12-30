import WSignalCount
/-!
# Single-shell transverse area and Dirichlet energy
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
variable {L : ℕ+} {a r b : ℕ} (j : ZMod L.val)
    (u : 4*a < L.val) (p : 0 < r) (m : 2*r ≤ a)

include p in
lemma ramp_sq (L : ℕ+) (a : ℕ) :
    ∑ j, (ramp (L:=L) a r j)^2 ≤ 5*r := by
  have e : (1:ℝ) ≤ r := by exact_mod_cast p
  refine (count_band (L:=L) (a:=a) (r:=r) zero_le_one ?_ ?_).trans ?_
  · intro j y
    have h : raw a r j.val ≠ 0 := fun h => y (by simp [ramp,h])
    have g := radius h
    omega
  · intro j
    obtain ⟨x,y⟩ := unit_ramp (L:=L) j p a
    exact pow_le_one₀ x y
  linarith only [e]

include u p m in
lemma jump_sq :
    ∑ j, (jump (L:=L) a r j)^2 ≤ 5/r := by
  have e : (1:ℝ) ≤ r := by exact_mod_cast p
  refine (count_band (L:=L) (a:=a) (r:=r) (sq_nonneg (1/(r:ℝ))) ?_ ?_).trans ?_
  · intro j y
    have h : jump (L:=L) a r j ≠ 0 := fun h => y (by simp [h])
    exact (active_band (L:=L) j u m h).1
  · intro j
    have b := pow_le_pow_left₀ (abs_nonneg _) (jump_bound (L:=L) j u p m) 2
    rwa [sq_abs] at b
  field_simp
  linarith only [e]

#print axioms ramp_sq
#print axioms jump_sq
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
