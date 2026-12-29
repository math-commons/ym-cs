import GibbsDegree
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Vertices Conditioning Function
variable {I J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input I α E ℂ) (P : Parameters) (v : α → ℂ)
    {N b R : ℝ} {A : Cover I J N}

variable [Fintype I] [LinearOrder I]

/-- The exponential spatial weight sits in V.coeff. The multiplier
v cancels it at physical values, uniformly in all source slots. -/
structure Local (A : Cover I J N) (b : ℝ) : Prop where
  row : CountableRows.Row V P
  unit : ∀ a, ‖v a‖ ≤ 1
  pay : ∀ a, ∀ i ∈ V.S a, ∀ j ∈ V.S a, exp (b*A.d i j)*‖v a‖ ≤ 1

def link (i j : I) (a : α) := if i ∈ V.S a ∧ j ∈ V.S a then price V P v a else 0
def matrix (i j : I) := ∑' a, link V P v i j a

omit [Fintype I] in
lemma link_nn (i j : I) (a : α) : 0 ≤ link V P v i j a := by
  unfold link
  split
  · exact price_nn V P v a
  exact le_rfl

omit [Fintype I] in
lemma matrix_nn (i j : I) : 0 ≤ matrix V P v i j := tsum_nonneg (link_nn V P v i j)

variable {V P v}

lemma Local.summable (t : Local V P v A b) (i j : I) :
    Summable (link V P v i j) := by
  have p : 0 ≤ 9*(P.δ/P.r) := mul_nonneg (by norm_num)
    (div_nonneg (P.tp.le.trans P.td) P.rp.le)
  refine Summable.of_nonneg_of_le (link_nn V P v i j) (fun a => ?_)
    ((CountableRows.absolute V P t.row).mul_left (9*(P.δ/P.r)))
  unfold link
  split
  · exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (V.charge_nn P a) (t.unit a)) p
  exact mul_nonneg p (V.charge_nn P a)

lemma Local.atom (t : Local V P v A b) (i : I) (a : α) :
    ∑ j, exp (b*A.d i j)*link V P v i j a ≤
      (9*(P.δ/P.r)/2304) * (if i ∈ V.S a then
        exp (8*(V.S a).card)*V.charge P a else 0) := by
  by_cases h : i ∈ V.S a
  · rw [if_pos h]
    have p : 0 ≤ 9*(P.δ/P.r) := mul_nonneg (by norm_num)
      (div_nonneg (P.tp.le.trans P.td) P.rp.le)
    have q := V.charge_nn P a
    have r := mul_nonneg p q
    refine le_trans (b := ∑ j, if j ∈ V.S a then 9*(P.δ/P.r)*V.charge P a else 0) ?_ ?_
    · apply sum_le_sum
      intro j _
      by_cases k : j ∈ V.S a
      · rw [link,if_pos ⟨h,k⟩,if_pos k,price]
        exact le_trans (le_of_eq (by ring))
          (mul_le_of_le_one_left r (t.pay a i h j k))
      rw [link,if_neg (fun e => k e.2),if_neg k,mul_zero]
    · rw [← sum_filter,show univ.filter (fun j => j ∈ V.S a) = V.S a by ext; simp,
        sum_const,nsmul_eq_mul]
      have z := mul_le_mul_of_nonneg_right (support_gain (V.S a).card) r
      linarith only [z]
  simp [link,h]

theorem Local.weighted (t : Local V P v A b) (i : I) :
    ∑ j, exp (b*A.d i j)*matrix V P v i j ≤ 1/1024 := by
  let f := fun j a => exp (b*A.d i j)*link V P v i j a
  have s (j) : Summable (f j) := (t.summable i j).mul_left _
  have p (j a) : 0 ≤ f j a := mul_nonneg (exp_pos _).le (link_nn V P v i j a)
  have q : 0 ≤ 9*(P.δ/P.r)/2304 := div_nonneg
    (mul_nonneg (by norm_num) (div_nonneg (P.tp.le.trans P.td) P.rp.le)) (by norm_num)
  unfold matrix
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (f := f) (fun j _ => s j)]
  refine Real.tsum_le_of_sum_le (fun a => sum_nonneg fun j _ => p j a) ?_
  intro F
  refine (sum_le_sum (fun a _ => t.atom i a)).trans ?_
  rw [← mul_sum,← sum_filter]
  refine (mul_le_mul_of_nonneg_left (t.row F i) q).trans ?_
  rw [show 9*(P.δ/P.r)/2304*P.C = 9/2304*(P.C*P.δ/P.r) by ring]
  linarith only [P.ball]

end YMCS.Gibbs
end
