import LoopMarkedPanelProduct
/-!
# An exact terminal operator criterion by prescribed contacts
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
variable (G : Series (Fin m)) {B : ℝ}

theorem contact_sum :
    decode p a e D (F * G) =
      ∑ U : Finset (Fin m), entry (Square.key U) F *
        decode p a e D (atom (Square.key U) 1 * G) := by
  unfold decode
  simp_rw [collect_eval]
  conv => lhs; arg 2; ext V; rw [split_entry]
  simp_rw [Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro V _
  apply sum_congr rfl
  intro W _
  rw [mul_left_comm]

def contactBound (B : ℝ) : Prop :=
  ∀ U : Finset (Fin m), ‖decode p a e D (atom (Square.key U) 1 * G)‖ ≤ B

theorem contact_all (b : 0 ≤ B) (ok : contactBound p a e D G B) :
    ‖decode p a e D (G*F)‖ ≤ B * ‖F‖ := by
  rw [mul_comm G,contact_sum]
  refine (norm_sum_le _ _).trans ?_
  have h := AbsoluteSeries.selection F (univ.image Square.key)
  rw [sum_image Square.key_unique.injOn] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h b)
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro U _
  rw [norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (ok U) (norm_nonneg _)

#print axioms contact_sum
#print axioms contact_all
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

