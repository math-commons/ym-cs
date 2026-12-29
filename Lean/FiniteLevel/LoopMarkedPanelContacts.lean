import LoopMarkedPanelVacant
/-!
# Exact occupied-slot reduction against the remaining series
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
variable (V : Finset (Fin m))

theorem pin_read :
    decode p a e D (atom (Square.key U) 1 * F) =
      a^U.card * decode p a e (Ink.test e U D) (cut (banned e U) F) := by
  rw [vacant,decode,collect_eval,Finset.mul_sum]
  refine Eq.trans ?_ (sum_subset (filter_subset (fun V => Disjoint U V) univ) ?_)
  · apply sum_congr rfl
    intro V h
    rw [cut,retain_entry]
    split
    next k => rw [clean _ _ _ _ _ _ k,mul_assoc]
    next k => rw [dirty _ _ _ _ _ _ (mem_filter.mp h).2 k,zero_mul,mul_zero,mul_zero]
  intro V h k
  have z : ¬ misses (banned e U) (Square.key V) :=
    fun y => k (mem_filter.mpr ⟨h,separate e U V y⟩)
  rw [cut,retain_entry,if_neg z,mul_zero,mul_zero]

lemma priced_pin {d : ℕ+} (B : ℝ)
    (ok : ‖decode p (factor d) e (Ink.test e U D) (cut (banned e U) F)‖ ≤
      d.val^U.card * B) :
    ‖decode p (factor d) e D (atom (Square.key U) 1 * F)‖ ≤ B := by
  rw [pin_read,norm_mul,norm_pow,factor_norm]
  refine (mul_le_mul_of_nonneg_left ok (by positivity)).trans ?_
  rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ (by exact_mod_cast d.ne_zero),one_pow,one_mul]

#print axioms pin_read
#print axioms priced_pin
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

