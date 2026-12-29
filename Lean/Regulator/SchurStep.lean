import SchurMetric

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! Exact quadratic elimination before constructing a minimizing field.
The analytic alias estimates do not enter the algebra of the minimum. -/

def step (l : ℕ+) (M : Shape) (τ : ℝ) (C : Cov (fine l M)) : Cov M :=
  fun q i => τ + ∑ p ∈ fiber l q, Complex.normSq (symbol l M p i) * C p i

lemma pos_step {τ : ℝ} (ht : 0 < τ) {C : Cov (fine l M)} (hc : Positive C) :
    Positive (step l M τ C) :=
  fun _ _ => add_pos_of_pos_of_nonneg ht (sum_nonneg fun p _ =>
    mul_nonneg (Complex.normSq_nonneg _) (hc p _).le)

def noiseCov (M : Shape) (τ : ℝ) : Cov M := fun _ _ => τ

lemma noise_pos {τ : ℝ} (ht : 0 < τ) (M : Shape) : Positive (noiseCov M τ) :=
  fun _ _ => ht

lemma split_cost (l : ℕ+) (τ : ℝ) (C : Cov (fine l M)) (z : Data M) :
    cost (step l M τ C) z = cost C (pull l z) + cost (noiseCov M τ) z := by
  unfold cost
  conv_rhs =>
    lhs
    rw [← sum_fiberwise univ (foldMode l M)]
  rw [add_comm,← sum_add_distrib]
  refine sum_congr rfl (fun q _ => ?_)
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [step,add_mul,sum_mul]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [pull,(mem_filter.mp hp).2,map_mul,Complex.normSq_conj]
  ring

lemma adjoint (β : ℝ) (u : Angle (fine l M)) {z : Data M} (hz : Horizontal z) :
    pair (normalized (β/l.val) ((grid l M).full u)) z =
      pair (normalized β u) (pull l z) := by
  unfold pair
  conv_rhs => rw [← sum_fiberwise univ (foldMode l M)]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  have d (i) :
      (normalized (β/l.val) ((grid l M).full u) q i * conj (z q i)).re =
        (∑ p ∈ fiber l q, (normalized β u p i * conj (pull l z p i)).re) -
        ((normalized (β/l.val) (fun y _ => (grid l M).leg u y) q 0 *
          k q i) * conj (z q i)).re := by
    rw [prediction_modes,sub_mul,Complex.sub_re,sum_mul,Complex.re_sum]
    congr 1
    · refine sum_congr rfl fun p hp => ?_
      simp only [pull,(mem_filter.mp hp).2,map_mul,starRingEnd_self_apply]
      rw [mul_comm (symbol l M p i),mul_assoc]
    · rw [mul_comm _ (k q i)]
      rfl
  simp_rw [d]
  rw [sum_sub_distrib,erase (hz.2 q),sub_zero]
  rfl

def residual (τ : ℝ) (a v : Data M) : Data M := fun p i => (a p i - v p i) / τ

lemma mismatch {τ : ℝ} (ht : 0 < τ) (a v z : Data M) :
    cost (noiseCov M τ) (residual τ a v - z) =
      cost (noiseCov M τ) (residual τ a v) + cost (noiseCov M τ) z -
        2 * (pair a z - pair v z) := by
  have h (p i) : τ * (residual τ a v p i * conj (z p i)).re =
      (a p i * conj (z p i)).re - (v p i * conj (z p i)).re := by
    rw [← Complex.re_ofReal_mul,← mul_assoc,residual,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne'),sub_mul,Complex.sub_re]
  simp only [cost,noiseCov,residual,Pi.sub_apply,Complex.normSq_sub,mul_sub,mul_add,
    sum_add_distrib,sum_sub_distrib,pair,mul_sum]
  unfold residual at h
  simp_rw [mul_left_comm τ (2:ℝ),h,mul_sub,sum_sub_distrib]

def quadratic (β τ : ℝ) (C : Cov (fine l M)) (a : Data M) (u : Angle (fine l M)) :=
  action C (normalized β u) +
  cost (noiseCov M τ) (residual τ a (normalized (β/l.val) ((grid l M).full u)))

theorem completion {τ : ℝ} (ht : 0 < τ) {C : Cov (fine l M)} (hc : Positive C)
    (β : ℝ) (a : Data M) (u : Angle (fine l M)) :
    let z := current (step l M τ C) a
    quadratic β τ C a u = action (step l M τ C) a +
      cost C (current C (normalized β u) - pull l z) +
      cost (noiseCov M τ) (residual τ a (normalized (β/l.val) ((grid l M).full u)) - z) := by
  intro z
  have hz : Horizontal z := horizontal (pos_step ht hc) a
  have e : cost C (pull l z) + cost (noiseCov M τ) z = action (step l M τ C) a :=
    (split_cost l τ C z).symm
  have f : pair a z = action (step l M τ C) a := self (pos_step ht hc) a
  rw [quadratic,square hc _ (pull_horizontal hz l),mismatch ht,adjoint β u hz,f]
  linarith

theorem bound {τ : ℝ} (ht : 0 < τ) {C : Cov (fine l M)} (hc : Positive C)
    (β : ℝ) (a : Data M) (u : Angle (fine l M)) :
    action (step l M τ C) a ≤ quadratic β τ C a u := by
  rw [completion ht hc]
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (cost_nonneg hc _))
    (cost_nonneg (noise_pos ht M) _)

theorem equality {τ : ℝ} (ht : 0 < τ) {C : Cov (fine l M)} (hc : Positive C)
    (β : ℝ) (a : Data M) (u : Angle (fine l M)) :
    let z := current (step l M τ C) a
    quadratic β τ C a u = action (step l M τ C) a ↔
      current C (normalized β u) = pull l z ∧
      residual τ a (normalized (β/l.val) ((grid l M).full u)) = z := by
  intro z
  rw [completion ht hc,add_assoc,add_eq_left,add_eq_zero_iff_of_nonneg (cost_nonneg hc _)
    (cost_nonneg (noise_pos ht M) _),cost_zero hc,cost_zero (noise_pos ht M),
    sub_eq_zero,sub_eq_zero]

end
end YMCS.Torus.Schur
