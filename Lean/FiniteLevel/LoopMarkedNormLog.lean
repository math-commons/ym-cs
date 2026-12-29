import LoopMarkedMultiply

/-!
# A finite coefficient estimate for the logarithm of a ratio
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

variable {β : Type}
include hw

lemma bucket_sum (B : Finset β) (f : β → Taylor α) :
    bucket m w (∑ i ∈ B, f i) ≤ ∑ i ∈ B, bucket m w (f i) := by
  induction B using Finset.induction_on with
  | empty => simp [bucket_zero]
  | insert i B h ih =>
    rw [sum_insert h,sum_insert h]
    exact (bucket_add m w hw _ _).trans (add_le_add le_rfl ih)

lemma bucket_limit {X : Taylor α} {v : ℝ} {f : β → Taylor α} {g : β → ℝ}
    (a : HasSum f X) (b : HasSum g v) (h : ∀ i, bucket m w (f i) ≤ g i) :
    bucket m w X ≤ v :=
  le_of_tendsto_of_tendsto' (((bucket_cont m w).tendsto _).comp a) b
    (fun F => (bucket_sum m w hw F f).trans (sum_le_sum (fun i _ => h i)))

open scoped Ring

lemma ratio_bucket (I J : Taylor α) (b : IsUnit J)
    (p : bucket m w (I-1) ≤ 1/16) (q : bucket m w (J-1) ≤ 1/16) :
    bucket m w (I*J⁻¹ʳ-1) ≤ 1/2 := by
  let Z := I*J⁻¹ʳ-1
  have a : Z*J = I-J := by
    unfold Z
    rw [sub_mul,mul_assoc,Ring.inverse_mul_cancel _ b,mul_one,one_mul]
  have c : Z = (I-1)-(J-1)-Z*(J-1) := by
    rw [mul_sub,a,mul_one]
    abel
  have r := (bucket_sub m w hw ((I-1)-(J-1)) (Z*(J-1))).trans
    (add_le_add ((bucket_sub m w hw _ _).trans (add_le_add p q))
      ((bucket_mul m w hw _ _).trans (mul_le_mul_of_nonneg_left q (bucket_pos m w hw Z))))
  rw [← c] at r
  change bucket m w Z ≤ _
  linarith

theorem bucket_log (X : Taylor α)
    (conv : Summable (fun n : ℕ => ‖X^(n+1)‖ / (n+1:ℝ)))
    (small : bucket m w X ≤ 1/2) : bucket m w (ArrayLog.series X) ≤ 1 := by
  have k (n : ℕ) : |(-1:ℝ)^n / (n+1:ℝ)| = (n+1:ℝ)⁻¹ := by
    rw [abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_pos (by positivity),one_div]
  have h : Summable (fun n : ℕ => ((-1:ℝ)^n/(n+1:ℝ)) • X^(n+1)) := by
    apply conv.of_norm_bounded
    intro n
    rw [norm_smul,Real.norm_eq_abs,k,div_eq_mul_inv,mul_comm]
  have y : HasSum (fun n : ℕ => (1/2:ℝ)^(n+1)) 1 := by
    have r := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (1/2:ℝ) < 1 by norm_num)).mul_right (1/2)
    norm_num [pow_succ] at r ⊢
    exact r
  apply bucket_limit m w hw h.hasSum y
  intro n
  rw [bucket_scale,k]
  refine (mul_le_of_le_one_left (bucket_pos m w hw _) ?_).trans
    ((bucket_pow m w hw _ _).trans (pow_le_pow_left₀ (bucket_pos m w hw _) small _))
  exact inv_le_one_of_one_le₀ (by simp)

#print axioms bucket_limit
#print axioms ratio_bucket
#print axioms bucket_log
end YMCS.Torus.WilsonLoop.Marked.High
