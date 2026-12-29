import CornerLift
import History
import Frames

/-!
# Uniform potential over a nonconstant sequence of dilations

Index i counts steps from the prescribed output back toward the fine
grid. b i is the product of the first i dilations in that order.
An Evolution carries the actual interval substitutions, unnormalized.
-/

namespace YMCS.CornerInterval
open Finset YMCS.History
noncomputable section

structure Scales where
  b : ℕ → ℝ
  d : ℕ → ℝ
  start : b 0 = 1
  lower : ∀ i, 2 ≤ d i
  step : ∀ i, b (i+1) = d i * b i

variable (S : Scales)

theorem grows (i : ℕ) : 2^i ≤ S.b i := by
  induction i with
  | zero => simp [S.start]
  | succ i ih =>
    rw [pow_succ', S.step]
    exact mul_le_mul (S.lower i) ih (by positivity) (by linarith [S.lower i])

theorem pos (i : ℕ) : 0 < S.b i := lt_of_lt_of_le (by positivity) (grows S i)

theorem total (n : ℕ) : ∑ i ∈ range n, (S.b i)⁻¹ ≤ 2 := by
  have h := Frames.geometric (q := (1/2 : ℝ)) (by norm_num) (by norm_num) n
  refine le_trans ?_ (h.trans (by norm_num))
  apply sum_le_sum
  intro i _
  rw [one_div, inv_pow]
  exact (inv_le_inv₀ (pos S _) (by positivity)).mpr (grows S _)

variable {V : ℕ → Type*} [∀ i, NormedAddCommGroup (V i)] {N n : ℕ}
  (E : Evolution V N) {C K : ℝ}

def Prefix (S : Scales) (E : Evolution V N) (C : ℝ) : Prop :=
  ∀ n ≤ N, ∀ i ≤ n, ∀ x, S.b n * ‖E.T i n x‖ ≤ C * (S.b i * ‖x‖)

/-- The C factor for the interval is used once on each contribution. -/
theorem accumulate (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : Prefix S E C)
    (hn : n ≤ N)
    (cost : ∀ i < n, S.b (i+1) * ‖E.f i‖ ≤ K * (S.b i)⁻¹) :
    S.b n * ‖E.x n - E.T 0 n (E.x 0)‖ ≤ C * (2*K) := by
  rw [identity E hn, add_sub_cancel_left]
  apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (pos S n).le).trans
  rw [mul_sum]
  have last := mul_le_mul_of_nonneg_left (total S n) (mul_nonneg hc hk)
  rw [mul_sum] at last
  refine le_trans ?_ (last.trans_eq (by ring))
  apply sum_le_sum
  intro i hi
  have hi' := mem_range.mp hi
  rw [mul_assoc]
  exact (hp n hn _ hi' _).trans (mul_le_mul_of_nonneg_left (cost _ hi') hc)

theorem whole (hc : 0 ≤ C) (hk : 0 ≤ K) (hp : Prefix S E C)
    (hn : n ≤ N)
    (cost : ∀ i < n, S.b (i+1) * ‖E.f i‖ ≤ K * (S.b i)⁻¹) :
    S.b n * ‖E.x n‖ ≤ C * (‖E.x 0‖ + 2*K) := by
  have a := accumulate S E hc hk hp hn cost
  have b := hp n hn 0 (Nat.zero_le _) (E.x 0)
  rw [S.start, one_mul] at b
  have h := norm_sub_le (E.x n - E.T 0 n (E.x 0)) (-(E.T 0 n (E.x 0)))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at h
  rw [mul_add, add_comm]
  exact (mul_le_mul_of_nonneg_left h (pos S n).le).trans (by
    rw [mul_add]
    exact add_le_add a b)

/-- T now denotes Whitney interpolation and f the J d correction. -/
theorem linear {J R : ℝ} (hc : 0 ≤ C) (hj : 0 ≤ J) (hr : 0 ≤ R)
    (hp : Prefix S E C) {z : ℕ → ℝ}
    (split : ∀ i < N, S.d i * ‖E.f i‖ ≤ J * z i)
    (curl : ∀ i < N, S.b i^2 * z i ≤ R)
    (hn : n ≤ N) :
    S.b n * ‖E.x n‖ ≤ C * (‖E.x 0‖ + 2*(J*R)) := by
  apply whole S E hc (mul_nonneg hj hr) hp hn
  intro i h
  have ha := h.trans_le hn
  rw [S.step, ← div_eq_mul_inv, le_div_iff₀ (pos S i)]
  calc
    _ = S.b i^2 * (S.d i * ‖E.f i‖) := by ring
    _ ≤ S.b i^2 * (J * z i) := mul_le_mul_of_nonneg_left (split i ha) (sq_nonneg _)
    _ = J * (S.b i^2 * z i) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (curl i ha) hj

/-- Now T denotes the actual linear lift. The quadratic remainder only
needs to be estimated on inputs already inside the substitution ball. -/
theorem nonlinear {D A : ℝ} (hc : 0 ≤ C) (hd : 0 ≤ D)
    (hp : Prefix S E C)
    (room : C * (‖E.x 0‖ + 2*(D*A^2)) ≤ A)
    (rem : ∀ i < N, S.b i * ‖E.x i‖ ≤ A →
      S.d i * ‖E.f i‖ ≤ D * ‖E.x i‖^2)
    (hn : n ≤ N) :
    S.b n * ‖E.x n‖ ≤ A ∧
    S.b n * ‖E.x n - E.T 0 n (E.x 0)‖ ≤ C * (2*(D*A^2)) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have fee : ∀ i < n, S.b (i+1) * ‖E.f i‖ ≤ D*A^2 * (S.b i)⁻¹ := by
      intro i h
      have hi := h.trans_le hn
      have hsize := (ih i h hi.le).1
      rw [S.step, ← div_eq_mul_inv, le_div_iff₀ (pos S i)]
      calc
        _ = S.b i^2 * (S.d i * ‖E.f i‖) := by ring
        _ ≤ S.b i^2 * (D * ‖E.x i‖^2) :=
          mul_le_mul_of_nonneg_left (rem i hi hsize) (sq_nonneg _)
        _ = D * (S.b i * ‖E.x i‖)^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (pos S i).le (norm_nonneg _)) hsize _) hd
    exact ⟨(whole S E hc (by positivity) hp hn fee).trans room,
      accumulate S E hc (by positivity) hp hn fee⟩

/-- Summable even with the quadratic loss from the crude first pass.
The terminal polynomial gives a closed inequality on every partial sum. -/
theorem polynomial (n : ℕ) :
    ∑ i ∈ range n, (1+(i:ℝ))^2 * (1/2:ℝ)^i ≤ 12 := by
  let f := fun k : ℕ => (2*(k:ℝ)^2+8*k+12)*(1/2:ℝ)^k
  have he (k : ℕ) : (1+(k:ℝ))^2 * (1/2:ℝ)^k = f k - f (k+1) := by
    simp only [f, Nat.cast_succ, pow_succ (1/2:ℝ)]
    ring
  simp_rw [he]
  rw [sum_range_sub']
  have hp : 0 ≤ f n := by unfold f; positivity
  exact (sub_le_self (f 0) hp).trans (by norm_num [f])

end
end YMCS.CornerInterval
