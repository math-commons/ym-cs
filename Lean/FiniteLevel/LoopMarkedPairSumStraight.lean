import LoopMarkedPairSumWord
/-!
# Clearing an ordinary interval gives the open Casimir scalar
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
namespace PairSum
open Ink (slot)
open Rod (Piece lives footprint)
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (e : Fin m → Fin n × Color × Color) (i j : Fin n)
    (A : Fin n → Fin n → ℝ) (D : Fin n → Block) (X Y : Block)
    (r t : Fin m) (z : ℂ)
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
variable (p : Panel.Rule n) (U : Finset (Fin m)) (a : ℂ)
    (y : ℝ)
variable (S : Finset (Fin n))

set_option maxHeartbeats 450000 in
lemma square (a : Axis) : generator a * generator a = -(1:Block) := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [show (⟨2,by decide⟩ : Axis) = 2 by rfl,generator,Colour.lie,Vacuum.algebra,
      Ball.unit,mul_apply,Fin.sum_univ_two,Matrix.one_apply,
      Ne.symm (show (2:Axis) ≠ 0 by decide),Ne.symm (show (2:Axis) ≠ 1 by decide),
      show (2:Axis) ≠ 0 by decide, show (2:Axis) ≠ 1 by decide]

theorem straight_word (u : i < j) (h : ∀ k, i ≤ k → k ≤ j → D k = 1)
    (c : X * X = -(1:Block)) :
    word (pinned i (pinned j D X) X) = -word D := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases j using Fin.cases with
    | zero => exact (not_lt_of_ge (Fin.zero_le _) u).elim
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        have g : ∀ k ≤ j, tail D k = 1 :=
          fun k w => h k.succ (Fin.zero_le _) (Fin.succ_le_succ_iff.mpr w)
        rw [head_tail,head_tail D,pinned_at,tail_0,tail_succ,move_left _ _ _ g,
          ← mul_assoc,c,h _ le_rfl u.le,one_mul,neg_mul,one_mul]
      | succ i =>
        rw [head_tail,head_tail D,tail_succ,tail_succ,
          pinned_off _ _ _ _ (Ne.symm (Fin.succ_ne_zero _)),
          pinned_off _ _ _ _ (Ne.symm (Fin.succ_ne_zero _))]
        rw [ih i j (tail D) (Fin.succ_lt_succ_iff.mp u)
          (fun k v w => h k.succ (Fin.succ_le_succ_iff.mpr v) (Fin.succ_le_succ_iff.mpr w)),
          mul_neg]

theorem straight (u : i < j) : Arc (Panel.ordinary n) i j (Icc i j) := by
  intro D h a
  change trace (word _) / 2 = -(trace (word D) / 2)
  rw [straight_word i j D _ u (fun k v w => h k (mem_Icc.mpr ⟨v,w⟩)) (square _),
    trace_neg,neg_div]

#print axioms square
#print axioms straight_word
#print axioms straight
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

