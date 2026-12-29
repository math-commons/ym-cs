import NewtonStride
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}

lemma PositiveSum.stride_error (h : PositiveSum f) (y : 0 < u) (z : f u ≤ 1)
    (a : u+2*k*r ≤ q) :
    |f (q+3*k*r) - truncate (stride f q r) 0 k| ≤ (1/2)^k := by
  obtain ⟨α,e,X,v,g⟩ := h
  have t (i : α) : X i ≤ 1 := by
    by_contra! w
    have z₁ := one_lt_pow₀ w y.ne'
    rw [g u y] at z
    exact z₁.not_ge ((single_le_sum (f := fun j => X j^u)
      (fun j _ => pow_nonneg (v j) u) (mem_univ i)).trans z)
  have a₀ : stride f q r = (fun j => ∑ i, stride (fun m => X i^m) q r j) :=
    funext fun j => g _ (by omega)
  rw [g u y] at z
  rw [g (q+3*k*r) (by omega),a₀,truncate_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ =>
    step_power (v i) (t i) a).trans ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) z

lemma Moments.stride_error (h : Moments f) (y : 0 < u) (z : f u < 1)
    (a : u+2*k*r ≤ q) :
    |f (q+3*k*r) - truncate (stride f q r) 0 k| ≤ (1/2)^k := by
  obtain ⟨w,p,g⟩ := h
  have t := truncate_tendsto (z := fun i => stride (w i) q r) (q := 0) (k := k)
    (f := stride f q r) (fun j _ _ => g _ (by omega))
  exact le_of_tendsto (((g (q+3*k*r) (by omega)).sub t).abs)
    (((g u y).eventually (gt_mem_nhds z)).mono (fun i e => (p i).stride_error y e.le a))

end
end YMCS.Torus.ShortTrace
