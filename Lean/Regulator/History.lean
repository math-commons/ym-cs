import Anchored
import Transport
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Transporting the actual additions through a finite history

The spaces can change at every integration. The maps need only be
additive in the transported term and may be chosen using the entire
history. Interval bounds are required only on the terms actually used.
-/

namespace YMCS.History

open Finset

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]

/-- The index is the creation grid. f i is created on grid i+1.
One can set T i j to zero when j < i. -/
structure Evolution (E : ℕ → Type*) [∀ n, NormedAddCommGroup (E n)] (J : ℕ) where
  T : ∀ i n, E i →+ E n
  x : ∀ i, E i
  f : ∀ i, E (i+1)
  diag : ∀ i ≤ J, T i i (x i) = x i
  step : ∀ i < J, x (i+1) = T i (i+1) (x i) + f i
  next : ∀ n ≤ J, ∀ i < n, T (i+1) n (T i (i+1) (x i)) = T i n (x i)

variable {J n : ℕ} (H : Evolution E J)

theorem identity (h : n ≤ J) :
    H.x n = H.T 0 n (H.x 0) + ∑ i ∈ range n, H.T (i+1) n (H.f i) := by
  let y := fun i => H.T i n (H.x i)
  have link (i : ℕ) (hi : i ∈ range n) : H.T (i+1) n (H.f i) = y (i+1) - y i := by
    have hin := mem_range.mp hi
    dsimp only [y]
    rw [H.step i (hin.trans_le h),map_add,H.next n h i hin,add_sub_cancel_left]
  rw [sum_congr rfl link,sum_range_sub]
  dsimp [y]
  rw [H.diag n h]
  abel

theorem estimate (h : n ≤ J) :
    ‖H.x n‖ ≤ ‖H.T 0 n (H.x 0)‖ + ∑ i ∈ range n, ‖H.T (i+1) n (H.f i)‖ := by
  rw [identity H h]
  exact (norm_add_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)

theorem by_age {T q K : ℝ} {u : ℕ → ℝ} (h : n ≤ J)
    (initial : ‖H.T 0 n (H.x 0)‖ ≤ T * (q^n * K))
    (aged : ∀ i < n, ‖H.T (i+1) n (H.f i)‖ ≤ T * (q^(n-1-i) * u i)) :
    ‖H.x n‖ ≤ T * (q^n * K + ∑ k ∈ range n, q^k * u (n-1-k)) := by
  refine (estimate H h).trans ?_
  rw [mul_add, mul_sum]
  apply add_le_add initial
  rw [← sum_range_reflect (fun i => ‖H.T (i+1) n (H.f i)‖) n]
  apply sum_le_sum
  intro k hk
  have hkn := mem_range.mp hk
  have hi := aged (n-1-k) (by omega)
  rwa [show n - 1 - (n - 1 - k) = k by omega] at hi

/-- In particular applies to the two transverse recursions of degrees
three and four with q equal to α or α/l², respectively. -/
theorem geometric {T q K A : ℝ} (h : n ≤ J)
    (hq : 0 ≤ q) (room : q < 1) (hA : 0 ≤ A) (hT : 0 ≤ T) (hk : 0 ≤ K)
    (initial : ‖H.T 0 n (H.x 0)‖ ≤ T * (q^n * K))
    (aged : ∀ i < n, ‖H.T (i+1) n (H.f i)‖ ≤ T * (q^(n-1-i) * A)) :
    ‖H.x n‖ ≤ T * (K + A*(1-q)⁻¹) :=
  (by_age H (u := fun _ => A) h initial aged).trans
    (Anchored.all_ages hq room hA hT hk (u := fun _ => A) (fun _ _ => le_rfl))

theorem density {K K₀ C T q : ℝ} (hq : 0 ≤ q) (room : q < 1) (hC : 0 ≤ C)
    (hT : 0 ≤ T) (h0 : 0 ≤ K₀) (start : K₀ ≤ K)
    (budget : T*(K₀ + (C+1)*(1-q)⁻¹) ≤ K)
    {u : ℕ → ℝ} (initial : ‖H.x 0‖ ≤ K₀)
    (single : ∀ i < J, ‖H.x i‖ ≤ K → u i ≤ 1)
    (first : ∀ n ≤ J, ‖H.T 0 n (H.x 0)‖ ≤ T * (q^n * K₀))
    (aged : ∀ n ≤ J, ∀ i < n, ‖H.T (i+1) n (H.f i)‖ ≤ T * (q^(n-1-i) * (C+u i))) :
    ∀ n ≤ J, ‖H.x n‖ ≤ K :=
  Anchored.uniform hq room hC hT h0 start budget (x := fun i => ‖H.x i‖)
    initial single (fun n h _ => by_age H (u := fun i => C+u i) h (first n h) (aged n h))

theorem field {C : ℝ} {w : ℕ → ℝ} (hC : 0 ≤ C) (hw : ∀ i < J, 0 ≤ w i)
    (first : ∀ n ≤ J, ‖H.T 0 n (H.x 0)‖ ≤ C)
    (aged : ∀ n ≤ J, ∀ i < n, ‖H.T (i+1) n (H.f i)‖ ≤ w i * ‖H.x i‖) :
    ‖H.x J‖ ≤ C * Real.exp (∑ i ∈ range J, w i) := by
  refine Transport.interval (Y := fun i => ‖H.x i‖) hC hw ?_
  intro n hn
  exact (estimate H hn).trans (add_le_add (first n hn)
    (sum_le_sum (fun i hi => aged n hn i (mem_range.mp hi))))

end YMCS.History
