import ShortError
set_option autoImplicit false
open Finset Filter Real
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j : ℕ} {x : ℝ} {f : ℕ → ℝ}

def PositiveSum (f : ℕ → ℝ) :=
  ∃ (α : Type) (_ : Fintype α) (X : α → ℝ), (∀ i, 0 ≤ X i) ∧
    ∀ n : ℕ, 0 < n → f n = ∑ i, X i^n

lemma PositiveSum.error (h : PositiveSum f) (y : 0 < u) (z : f u ≤ 1)
    (a : u+2*k ≤ q) :
    |f (q+3*k) - truncate f q k| ≤ (1/2)^k := by
  obtain ⟨α,e,X,v,g⟩ := h
  have t (i : α) : X i ≤ 1 := by
    by_contra! w
    have z₁ := one_lt_pow₀ w y.ne'
    rw [g u y] at z
    exact z₁.not_ge ((single_le_sum (f := fun j => X j^u)
      (fun j _ => pow_nonneg (v j) u) (mem_univ i)).trans z)
  have r : truncate f q k = ∑ i, truncate (fun m => X i^m) q k := by
    rw [← truncate_sum (fun i m => X i^m)]
    unfold truncate delta
    have a₀ (j : ℕ) := g (q+j) (by omega)
    simp only [a₀]
  rw [g u y] at z
  rw [g (q+3*k) (by omega),r,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    approx_power (v i) (t i) a).trans ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) z

lemma PositiveSum.middle (h : PositiveSum f) {a b c : ℕ} (x : 0 < a) (y : 0 < c)
    (e : b+b = a+c) : f b ^ 2 ≤ f a * f c := by
  obtain ⟨α,d,X,v,g⟩ := h
  rw [g a x,g b (by omega),g c y]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun i _ => pow_nonneg (v i) _)
    (fun i _ => pow_nonneg (v i) _) (fun i _ => ?_)
  rw [sq,← pow_add,e,pow_add]

end
end YMCS.Torus.ShortTrace
