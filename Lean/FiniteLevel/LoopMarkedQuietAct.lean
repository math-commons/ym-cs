import LoopMarkedQuietAccount
/-!
# Vanishing of the isolated insertion earns a footprint factor in its variation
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
variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)
variable (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ)

variable {s J d level debt} (t : Budget p (Panel.factor d) s J d level debt)

lemma act_on_body (q : Piece e) (g : States m) {B : ℝ} (nn : 0 ≤ B)
    (h : ∀ V, footprint e V = q.body → ‖g V‖ ≤ B) :
    ‖act q.series g ∅‖ ≤ q.cost * B := by
  have b := AbsoluteSeries.selection q.series (univ.image Square.key)
  rw [sum_image Square.key_unique.injOn] at b
  simp only [act,empty_union,disjoint_empty_left,filter_true]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (b.trans q.bound) nn))
  rw [sum_mul]
  apply sum_le_sum
  intro V _
  rw [norm_mul]
  by_cases z : entry (Square.key V) q.series = 0
  · simp [z]
  exact mul_le_mul_of_nonneg_left (h V (q.exactly _ z)) (norm_nonneg _)

def Quiet (p : Rule n) (a : ℂ) (q : Piece e) : Prop :=
  q.scalar = 0 ∧ Panel.decode p a e 1 q.series = 0

lemma on_base :
    act F (process p a s ∅) ∅ = Panel.decode p a e 1 F := by
  rw [apply_piece,sum_empty,sum_empty,NormedSpace.exp_zero,neg_zero,Complex.exp_zero,
    mul_one,one_mul,exact_node,Square.key_empty,
    show (atom (0:Fin m →₀ ℕ) 1 : Series (Fin m)) = 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],one_mul]

#print axioms act_on_body
#print axioms on_base
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

