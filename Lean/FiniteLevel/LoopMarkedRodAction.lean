import LoopMarkedRodCancel
/-!
# The insertion operator and its absolute norm bound on preoccupied states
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
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace

abbrev States (m : ℕ) := Finset (Fin m) → ℂ

def act (F : Series (Fin m)) (g : States m) (U : Finset (Fin m)) :=
  ∑ V : Finset (Fin m) with Disjoint U V, entry (Square.key V) F * g (U ∪ V)

lemma act_node (c : ℂ) :
    act F (fun V => c * node p a e V G) U = c * node p a e U (F * G) := by
  rw [act,node_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro V _
  rw [mul_left_comm]

lemma act_sub (g f : States m) : act F (g-f) U = act F g U - act F f U := by
  simp only [act,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma act_bound (g : States m) {B : ℝ} (nn : 0 ≤ B) (h : ∀ V, ‖g (U ∪ V)‖ ≤ B) :
    ‖act F g U‖ ≤ ‖F‖ * B := by
  let T := univ.filter (fun V : Finset (Fin m) => Disjoint U V)
  have b := AbsoluteSeries.selection F (T.image Square.key)
  rw [sum_image Square.key_unique.injOn] at b
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right b nn))
  rw [sum_mul]
  apply sum_le_sum
  intro V _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h V) (norm_nonneg _)

#print axioms act_node
#print axioms act_sub
#print axioms act_bound
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

