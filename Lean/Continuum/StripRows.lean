import StripShift
/-! Summation over countably many initial and intermediate indices and the sharp diagonal Cauchy–Schwarz estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {A B : ℕ × ℕ → ℝ} {E q U : ℕ → ℝ} {d : ℕ} {H : ℝ}

def row (A : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (s : ℝ) (i : ℕ) :=
  ∑' j, term A E s (i,j)

def outside (A : ℕ × ℕ → ℝ) (E : ℕ → ℝ) (d : ℕ) (s : ℝ) :=
  ∑' i, row A E s (i+d)

lemma row_series (a : Summable (term A E s)) (d : ℕ) :
    Summable (fun i => row A E s (i+d)) :=
  (summable_nat_add_iff d).mpr (a.hasSum.prod_fiberwise
    (fun i => (a.prod_factor i).hasSum)).summable

lemma outside_sum (nn : ∀ i, 0 ≤ A i) (a : Summable (term A E s)) (d : ℕ) :
    HasSum (bad A E d s) (outside A E d s) := by
  have h (i : ℕ × ℕ) : 0 ≤ term A E s i := mul_nonneg (nn _) (exp_pos _).le
  have w : Summable (bad A E d s) :=
    Summable.of_nonneg_of_le (fun i => by unfold bad; split; exact h _; exact le_rfl)
      (fun i => by unfold bad; split; exact le_rfl; exact h _) a
  have f : HasSum (fun i => if d ≤ i then row A E s i else 0) (∑' i, bad A E d s i) := by
    apply w.hasSum.prod_fiberwise
    intro i
    by_cases p : d ≤ i
    · simp only [bad,if_pos p]
      exact (a.prod_factor i).hasSum
    simp [bad,p]
  have g := f.summable.sum_add_tsum_nat_add d
  rw [f.tsum_eq,sum_eq_zero (fun i u => if_neg (not_le.mpr (mem_range.mp u))),zero_add] at g
  simp only [show ∀ i : ℕ, d ≤ i+d from fun i => by omega,if_true] at g
  unfold outside
  rw [g]
  exact w.hasSum

lemma diagonal_bound (b : ∀ i, 0 ≤ B i) (a : HasSum B H) (d n : ℕ) :
    ∑ i ∈ range n, B (i+d,i+d) ≤ H := by
  let e (i : ℕ) := (i+d,i+d)
  have v : Function.Injective e := by
    intro i j p
    exact Nat.add_right_cancel (congrArg Prod.fst p)
  have w := a.summable.sum_le_tsum ((range n).image e) (fun i _ => b i)
  rw [sum_image v.injOn,a.tsum_eq] at w
  exact w

theorem diagonal_cs (d : ℕ) (v : Summable (fun i => U (i+d)))
    (p : ∀ i, 0 ≤ q i) (u : Summable (fun i => q (i+d)))
    (b : ∀ i, 0 ≤ B i) (a : HasSum B H)
    (k : ∀ i, d ≤ i → U i ^ 2 ≤ q i * B (i,i)) :
    (∑' i, U (i+d))^2 ≤ (∑' i, q (i+d)) * H := by
  refine le_of_tendsto_of_tendsto' (v.hasSum.tendsto_sum_nat.pow 2)
    (u.hasSum.tendsto_sum_nat.mul_const H) fun n => ?_
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range n) (fun i _ => p (i+d))
    (fun i _ => b (i+d,i+d)) (fun i _ => k (i+d) (by omega))).trans ?_
  exact mul_le_mul_of_nonneg_left (diagonal_bound b a d n) (sum_nonneg fun i _ => p _)

end Strip

end Exterior
end YMCS.Five
end
