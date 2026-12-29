import IdleDet
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

variable {D F : Kernel N} (d : Cut D) (w : Commute D F)

include d w in
lemma pad_sq (x : Vec N) : ‖act (pad D F) x‖^2 =
    ‖act F (act D x)‖^2 + ‖act (1-D) x‖^2 := by
  rw [show pad D F = D*F+(1-D) by rw [pad,mul_sub,mul_one]; abel,run_add,run_mul,
    d.split,← run_mul,w.eq,run_mul]

include d w in
lemma pad_upper (g : ∀ x : Vec N, ‖act F x‖ ≤ 5*‖x‖) :
    ‖pad D F‖ ≤ 5 := by
  rw [← l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  change ‖act (pad D F) x‖ ≤ _
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (by positivity)
  rw [pad_sq d w,mul_pow,← d.balance x]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) (g (act D x)) 2,
    sq_nonneg ‖act (1-D) x‖]

include d w in
lemma pad_lower {C : ℝ} (p : 1 ≤ C) (g : ∀ x : Vec N, ‖x‖ ≤ C*‖act F x‖)
    (x : Vec N) : ‖x‖ ≤ C*‖act (pad D F) x‖ := by
  have h : 0 < C := zero_lt_one.trans_le p
  apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (by positivity)
  rw [mul_pow,pad_sq d w,← d.balance x,mul_add]
  have e := pow_le_pow_left₀ (norm_nonneg _) (g (act D x)) 2
  rw [mul_pow] at e
  exact add_le_add e (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ p))
end
end YMCS.Torus.WilsonFree.Layers
