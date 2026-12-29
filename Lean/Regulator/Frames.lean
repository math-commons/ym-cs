import Transport
import Mathlib.Tactic.Group

/-!
# Keeping the frame products through a whole stationary interval

Here k starts at the final grid and counts steps back toward the
initial face. The fixed overall factor b^(2+j) is already in Y and E.
-/

namespace YMCS.Frames

open Finset Real

theorem corner {G : Type*} [Group G] (g g' h : G) :
    g'⁻¹ * (g' * h * g⁻¹) = h * g⁻¹ := by group

/-- Compose the estimates for H at the successive roots. -/
theorem moving {V : Type*} [SeminormedAddCommGroup V] {n : ℕ}
    {Y E : ℕ → V} {T : ℕ → V → V} {a e : ℕ → ℝ} {C : ℝ}
    (nn : ∀ k < n, 0 ≤ a k)
    (step : ∀ k < n, Y (k+1) = T k (Y k + E k))
    (initial : ‖Y 0‖ ≤ C) (err : ∀ k < n, ‖E k‖ ≤ e k)
    (frames : ∀ k < n, ∀ v, ‖T k v‖ ≤ (1+a k)*‖v‖) :
    ‖Y n‖ ≤ (C + ∑ k ∈ range n, e k) * exp (∑ k ∈ range n, a k) := by
  induction n with
  | zero => simpa using initial
  | succ n ih =>
    have h := ih (fun k hk => nn k (by omega)) (fun k hk => step k (by omega))
      (fun k hk => err k (by omega)) (fun k hk => frames k (by omega))
    have ak := nn n (by omega)
    have ek := err n (by omega)
    have pos : 0 ≤ ∑ k ∈ range n, a k :=
      sum_nonneg fun k hk => nn k (Nat.lt_succ_of_lt (mem_range.mp hk))
    have aux := mul_le_mul_of_nonneg_left (one_le_exp pos) ((norm_nonneg _).trans ek)
    have expB : 1+a n ≤ exp (a n) := by rw [add_comm]; exact add_one_le_exp _
    rw [step n (Nat.lt_succ_self n), sum_range_succ, sum_range_succ, exp_add]
    refine (frames n (Nat.lt_succ_self n) _).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_right expB (norm_nonneg _))
    rw [← mul_assoc (C + _), mul_comm _ (exp (a n))]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact (norm_add_le _ _).trans (by linarith only [h,ek,aux])

theorem geometric {q : ℝ} (h : 0 ≤ q) (l : q < 1) (n : ℕ) :
    ∑ i ∈ range n, q^i ≤ (1-q)⁻¹ := by
  have hs := hasSum_geometric_of_lt_one h l
  exact (hs.summable.sum_le_tsum (range n) (fun i _ => pow_nonneg h i)).trans_eq hs.tsum_eq

theorem covariant {V : Type*} [SeminormedAddCommGroup V]
    {Y E : ℕ → V} {T : ℕ → V → V} {A B C α : ℝ} {n : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hl : 0 ≤ α) (hu : α < 1)
    (step : ∀ k < n, Y (k+1) = T k (Y k + E k))
    (initial : ‖Y 0‖ ≤ C) (err : ∀ k < n, ‖E k‖ ≤ B*(1/2 : ℝ)^k)
    (frames : ∀ k < n, ∀ v, ‖T k v‖ ≤ (1+A*α^k)*‖v‖) :
    ‖Y n‖ ≤ (C+2*B) * exp (A*(1-α)⁻¹) := by
  have h := moving (a := fun k => A*α^k) (fun k _ => by positivity)
    step initial err frames
  rw [← mul_sum, ← mul_sum] at h
  apply h.trans
  apply mul_le_mul _ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (geometric hl hu n) ha))
    (exp_pos _).le (by positivity)
  have r := geometric (q := (1/2 : ℝ)) (by norm_num) (by norm_num) n
  linarith only [mul_le_mul_of_nonneg_left r hb]

end YMCS.Frames
