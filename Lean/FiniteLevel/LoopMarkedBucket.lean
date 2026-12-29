import LoopMarkedConvolution

/-!
# An arbitrary product price on the divisors of one occurrence monomial
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

def amount (n : α →₀ ℕ) := n.prod fun a k => (w a)^k

def bucket (X : Taylor α) :=
  ∑ n ∈ below m, amount w n * ‖entry n X‖

lemma amount_add (u v : α →₀ ℕ) :
    amount w (u+v) = amount w u * amount w v :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)

lemma amount_unit (a : α) : amount w (Finsupp.single a 1) = w a := by
  rw [amount,Finsupp.prod_single_index (by simp),pow_one]

lemma bucket_cont : Continuous (bucket m w) := by
  unfold bucket
  apply continuous_finsetSum
  intro n _
  exact continuous_const.mul ((projection n).continuous.norm)

lemma bucket_zero : bucket m w 0 = 0 := by
  have g (n : α →₀ ℕ) : entry n (0 : Taylor α) = 0 := map_zero (projection n)
  simp [bucket,g]

lemma bucket_one : bucket m w 1 = 1 := by
  rw [bucket,sum_eq_single 0]
  · simp [entry_unit,amount]
  · intro i _ hi
    simp [entry_unit,hi.symm]
  exact fun h => (h ((below_iff _ _).mpr bot_le)).elim

lemma bucket_scale (r : ℝ) (X : Taylor α) : bucket m w (r • X) = |r| * bucket m w X := by
  rw [bucket,bucket,mul_sum]
  exact sum_congr rfl fun i _ => by rw [AbsoluteSeries.scale,norm_smul,Real.norm_eq_abs,mul_left_comm]

include hw
lemma amount_pos (n : α →₀ ℕ) : 0 ≤ amount w n :=
  prod_nonneg fun a _ => pow_nonneg (hw a) _

lemma bucket_pos (X : Taylor α) : 0 ≤ bucket m w X :=
  sum_nonneg fun _ _ => mul_nonneg (amount_pos w hw _) (norm_nonneg _)

lemma bucket_select (X : Taylor α) : amount w m * ‖entry m X‖ ≤ bucket m w X :=
  single_le_sum (f:=fun n => amount w n * ‖entry n X‖)
    (fun _ _ => mul_nonneg (amount_pos w hw _) (norm_nonneg _)) ((below_iff _ _).mpr le_rfl)

lemma bucket_add (X Y : Taylor α) :
    bucket m w (X+Y) ≤ bucket m w X + bucket m w Y := by
  rw [bucket,bucket,bucket,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add,AbsoluteSeries.add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (amount_pos w hw i)

lemma bucket_sub (X Y : Taylor α) :
    bucket m w (X-Y) ≤ bucket m w X + bucket m w Y := by
  rw [sub_eq_add_neg]
  apply (bucket_add m w hw _ _).trans_eq
  rw [← neg_one_smul ℝ Y,bucket_scale,abs_neg,abs_one,one_mul]

#print axioms amount_add
#print axioms amount_unit
#print axioms bucket_cont
#print axioms bucket_scale
#print axioms bucket_select
#print axioms bucket_add
#print axioms bucket_sub
end YMCS.Torus.WilsonLoop.Marked.High
