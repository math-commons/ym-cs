import GibbsBias
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}

def increment (P : (I → E) → ℝ) (s : Finset I) (i : I) (x : I → E) :=
  P (mask (insert i s) x) - P (mask s x)

def rootLip (R : ℝ) (H : I → I → ℝ) (i j : I) :=
  (if j = i then R/32 else 0) + R*H i j

omit [Fintype I] in
lemma charge_nn (p : ∀ i j, 0 ≤ H i j) (r : 0 < R) (i j : I) :
    0 ≤ rootLip R H i j := by
  unfold rootLip
  exact add_nonneg (by split <;> positivity) (mul_nonneg r.le (p i j))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma Tame.charge_root (t : Tame A b R P H) (hb : 0 ≤ b) (r : 0 < R) (i : I)
    (z : A.d i i = 0) : cost (A.cell i hb) (rootLip R H i) ≤ R := by
  have e : ∑ j, exp (b*A.d i j)*(if j = i then R/32 else 0) = R/32 := by
    rw [sum_eq_single i]
    · simp [z]
    · intro j _ n; rw [if_neg n,mul_zero]
    · simp
  change (∑ j, exp (b*A.d i j)*((if j = i then R/32 else 0) + R*H i j)) ≤ R
  simp_rw [mul_add,sum_add_distrib,e,mul_left_comm _ R,← mul_sum]
  linarith only [r,mul_le_mul_of_nonneg_left (t.row i) r.le]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma Tame.increment_bound (t : Tame A b R P H) (r : 0 < R)
    {s : Finset I} {i : I} (n : i ∉ s) :
    Lip R (increment P s i) (rootLip R H i) := by
  intro x hx j z hz
  have a := mask_in hx r.le s
  unfold increment
  rw [mask_add,mask_add,mask_update]
  by_cases h : j = i
  · subst j
    rw [if_neg n,update_self,sub_sub_sub_cancel_right]
    refine (t.slope.two a _ hz (hx i)).trans (mul_le_mul_of_nonneg_right ?_ dist_nonneg)
    rw [rootLip,if_pos rfl]
    exact le_add_of_nonneg_right (mul_nonneg r.le (t.pos i i))
  rw [update_of_ne (Ne.symm h)]
  by_cases g : j ∈ s
  · rw [if_pos g,show ∀ a b c d : ℝ, a-b-(c-d) = a-c-(b-d) by intros; ring]
    refine (t.mixed _ a i j (Ne.symm h) _ (hx i) z hz).trans ?_
    rw [rootLip,if_neg h,zero_add,show mask s x j = x j by simp [mask,g],
      show mask s x i = 0 by simp [mask,n],mul_comm R]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mem_closedBall.mp (hx i)) (t.pos i j)) dist_nonneg
  · rw [if_neg g,sub_self,abs_zero]
    exact mul_nonneg (charge_nn t.pos r i j) dist_nonneg

end YMCS.Gibbs
end
