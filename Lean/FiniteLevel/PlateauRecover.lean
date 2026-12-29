import PlateauDirect
/-!
# An inverse estimate from a finite family of alternating trace sums
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
lemma root_small (p : 0 ≤ x) (q : x ≤ (1/2)^k) (i : 0 < k) :
    x ^ (1/(k:ℝ)) ≤ 1/2 := by
  apply le_of_pow_le_pow_left₀ i.ne' (by norm_num)
  rw [← Real.rpow_natCast,← Real.rpow_mul p,div_mul_cancel₀ _ (by positivity),rpow_one]
  exact q

lemma lower_test (p : 0 ≤ x) (q : x < 1/2 → x ≤ (1/2)^k) (i : 0 < k) :
    small x ≤ 4^k * high 1 (1/k) k x := by
  rw [small]
  split
  next y =>
    have d := root_small p (q y) i
    have z : 1 ≤ 4 * (x^(1/(k:ℝ))-1)^2 := by nlinarith
    have s := one_le_pow₀ z (n:=k)
    rw [mul_pow] at s
    rw [high,rpow_one]
    linarith only [mul_le_mul_of_nonneg_left s p]
  exact mul_nonneg (by positivity) (high_nn p _ _ _)

lemma smaller (e : 0 ≤ δ) (q : δ ≤ 1/64) (v : 0 < k) :
    (4*δ)^k ≤ (1/2:ℝ)^(k+1) := by
  have g : 4*δ ≤ (1/2:ℝ)^2 := by linarith
  refine (pow_le_pow_left₀ (by positivity) g k).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem recover (w : HeatList f X) (e : 0 ≤ δ) (q : δ ≤ 1/64)
    (a : ∀ k, 0 < k → k ≤ K →
      |jump (1/k) (fun s => exp (f s)) (2*k) 1| ≤ δ^k) (i : 0 < K) :
    Tail X ((4*δ)^K) := by
  induction K with
  | zero => omega
  | succ k ih =>
    have d (j : ℕ) : X j < 1/2 → X j ≤ (1/2:ℝ)^(k+1) := by
      intro g
      rcases (Nat.zero_le k).eq_or_lt with u|u
      · subst k
        simpa using g.le
      have c := (ih (fun l p v => a l p (v.trans (Nat.le_succ k))) u).single w.1 j
      rw [small,if_pos g] at c
      exact c.trans (smaller e q u)
    refine ⟨_,(summable_small w).hasSum,?_⟩
    have h := high_sum w (by positivity : (0:ℝ) < 1/((k+1:ℕ):ℝ)) one_pos (k+1)
    have g := hasSum_le (fun j => lower_test (w.1 j) (d j) i)
      (summable_small w).hasSum (h.mul_left (4^(k+1)))
    rw [mul_pow]
    exact g.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (a _ i le_rfl)) (by positivity))

#print axioms root_small
#print axioms lower_test
#print axioms smaller
#print axioms recover
end YMCS.Marked.FiniteLevel.Plateau
