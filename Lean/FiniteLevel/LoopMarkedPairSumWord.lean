import LoopMarkedPairSumBalance
/-!
# An occupied generator can move to the end through identity fillers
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

def word (D : Fin n → Block) := (List.ofFn D).prod
def tail (D : Fin (n+1) → Block) := fun i : Fin n => D i.succ

lemma head_tail (D : Fin (n+1) → Block) : word D = D 0 * word (tail D) := by
  rw [word,List.ofFn_succ,List.prod_cons]
  rfl

lemma tail_0 (D : Fin (n+1) → Block) : tail (pinned 0 D X) = tail D := by
  funext i
  exact pinned_off _ _ _ _ (Fin.succ_ne_zero i)

lemma tail_succ (D : Fin (n+1) → Block) :
    tail (pinned i.succ D X) = pinned i (tail D) X := by
  funext j
  by_cases h : j = i
  · subst j
    rw [tail,pinned_at,pinned_at]
  rw [tail,pinned_off _ _ _ _ (Fin.succ_inj.not.mpr h),pinned_off _ _ _ _ h]
  rfl

lemma move_left (h : ∀ j ≤ i, D j = 1) : word (pinned i D X) = X * word D := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [head_tail,head_tail D,pinned_at,tail_0,h 0 le_rfl,one_mul]
    | succ i =>
      rw [head_tail,head_tail D,tail_succ,pinned_off _ _ _ _ (Ne.symm (Fin.succ_ne_zero _)),
        h _ (Fin.zero_le _),one_mul,one_mul]
      exact ih i (tail D) (fun j y => h j.succ (Fin.succ_le_succ_iff.mpr y))

lemma word_one (n : ℕ) : word (1 : Fin n → Block) = 1 := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [head_tail,show tail (1 : Fin (n+1) → Block) = 1 from rfl,ih,Pi.one_apply,one_mul]

lemma move_right (h : ∀ j ≥ i, D j = 1) : word (pinned i D X) = word D * X := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      have g : tail D = 1 := funext fun j => h j.succ (Fin.zero_le _)
      rw [head_tail,head_tail D,pinned_at,tail_0,g,h 0 le_rfl,one_mul]
      rw [word_one,mul_one,one_mul]
    | succ i =>
      rw [head_tail,head_tail D,tail_succ,pinned_off _ _ _ _ (Ne.symm (Fin.succ_ne_zero _)),
        mul_assoc]
      exact congrArg (D 0 * ·) (ih i (tail D) (fun j y => h j.succ (Fin.succ_le_succ_iff.mpr y)))

#print axioms head_tail
#print axioms tail_0
#print axioms tail_succ
#print axioms move_left
#print axioms move_right
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

