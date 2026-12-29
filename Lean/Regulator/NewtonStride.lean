import ShortWilson
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}

def stride (f : ℕ → ℝ) (q r : ℕ) := fun j => f (q+j*r)

lemma scale_truncate (c : ℝ) (f : ℕ → ℝ) (q k : ℕ) :
    truncate (fun j => c*f j) q k = c*truncate f q k := by
  unfold truncate delta
  simp only [mul_sum,sum_mul,mul_ite,mul_zero,mul_assoc]

lemma step_power (h : 0 ≤ x) (b : x ≤ 1) (a : u + 2*k*r ≤ q) :
    |x^(q+3*k*r) - truncate (stride (fun n => x^n) q r) 0 k| ≤ x^u * (1/2)^k := by
  have d := approx_power (pow_nonneg h r) (pow_le_one₀ h b) (q := 2*k)
    (u := 0) (k := k) (by omega)
  have c (n : ℕ) :
      x^(q+n*r) = x^(q-2*k*r)*(x^r)^(2*k+n) := by
    rw [← pow_mul',← pow_add,add_mul,show q-2*k*r+(2*k*r+n*r)=q+n*r by omega]
  have z : stride (fun n => x^n) q r = fun j => x^(q-2*k*r) * (fun n => (x^r)^(2*k+n)) j :=
    funext c
  have s : truncate (fun n => (x^r)^(2*k+n)) 0 k = truncate (fun n => (x^r)^n) (2*k) k := by
    simp only [truncate,delta,zero_add]
  rw [c,z,scale_truncate,s,← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg h _)]
  rw [pow_zero,one_mul] at d
  exact mul_le_mul (pow_le_pow_of_le_one h b (by omega)) d (abs_nonneg _) (by positivity)

end
end YMCS.Torus.ShortTrace
