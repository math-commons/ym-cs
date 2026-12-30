import WSignalBands
/-!
# Exact support-count estimate for a finite annulus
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

lemma count_band {f : ZMod L.val → ℝ} {D : ℝ} (d : 0 ≤ D)
    (low : ∀ j, f j ≠ 0 → a ≤ j.val + 2*r ∧ j.val ≤ a + 2*r)
    (high : ∀ j, f j ≤ D) :
    ∑ j, f j ≤ (4*r+1:ℝ) * D := by
  let S := univ.filter (fun j => f j ≠ 0)
  have c : S.card ≤ 4*r+1 := by
    rw [← card_range (4*r+1)]
    refine card_le_card_of_injOn (fun j => j.val+2*r-a) ?_ ?_
    · intro j hj
      have y := low j (mem_filter.mp hj).2
      exact mem_range.mpr (by dsimp only; omega)
    intro i hi j hj e
    have g := low i (mem_filter.mp hi).2
    have k := low j (mem_filter.mp hj).2
    apply ZMod.val_injective L.val
    dsimp only at e
    omega
  calc
    ∑ j, f j = ∑ j ∈ S, f j := by
      rw [show S = univ.filter (fun j => f j ≠ 0) from rfl,sum_filter]
      apply sum_congr rfl
      intro j _
      split <;> simp_all
    _ ≤ ∑ _ ∈ S, D := sum_le_sum fun i _ => high i
    _ = (S.card:ℝ)*D := by simp
    _ ≤ (4*r+1:ℝ)*D := mul_le_mul_of_nonneg_right (by exact_mod_cast c) d

#print axioms count_band
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
