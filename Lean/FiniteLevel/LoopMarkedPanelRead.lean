import LoopMarkedPanel
/-!
# Occupied-slot charges in a bounded several-trace contraction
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
open Matrix
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U : Finset (Fin m)) (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)
open NormedSpace

def weighted := a ^ U.card * p.fn (Ink.test e U D)
def decode : Series (Fin m) →L[ℝ] ℂ :=
  collect Square.key (fun U => weighted p a e U D)

theorem decodes : Respects (decode p a e D) := collect_scale _ _

theorem weighted_norm (h : ∀ i, ‖D i‖ ≤ 1) : ‖weighted p a e U D‖ ≤ ‖a‖^U.card := by
  rw [weighted,norm_mul,norm_pow]
  refine mul_le_of_le_one_right (by positivity) (p.unit _ ?_)
  intro i
  unfold Ink.test Ink.piece
  split
  · exact h _
  split
  · exact basis_norm _ _
  simp

theorem weighted_zero (i : Fin n) (h : Ink.test e U D i = 0) : weighted p a e U D = 0 := by
  let A := Ink.test e U D
  have k := p.add 1 A A A i (by simp [A,h]) (fun _ _ => ⟨rfl,rfl⟩)
  rw [one_mul] at k
  exact mul_eq_zero_of_right _ (add_left_cancel ((add_zero _).trans k)).symm

theorem decode_bound (ha : ‖a‖ ≤ 1) (h : ∀ i, ‖D i‖ ≤ 1) :
    ‖decode p a e D F‖ ≤ ‖F‖ := by
  rw [decode,collect_eval]
  refine (norm_sum_le _ _).trans ?_
  have b := AbsoluteSeries.selection F (univ.image Square.key)
  rw [sum_image Square.key_unique.injOn] at b
  exact le_trans (sum_le_sum fun U _ => (norm_mul _ _).le.trans
    (mul_le_of_le_one_left (norm_nonneg _)
      ((weighted_norm p a e U D h).trans (pow_le_one₀ (norm_nonneg _) ha)))) b

#print axioms decodes
#print axioms weighted_norm
#print axioms weighted_zero
#print axioms decode_bound
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

