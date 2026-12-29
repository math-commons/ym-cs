import NewtonNoise
import NewtonMoments
import ShortStart
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.ShortTrace
noncomputable section
variable {n m q u k i j r : ℕ} {x : ℝ} {f g : ℕ → ℝ} {A B : ℝ}
variable {L R F C ε δ c w y : ℝ}

def predict (g : ℕ → ℝ) (w : ℝ) (q r k : ℕ) : ℝ :=
  exp ((q+3*k*r:ℕ)*w) *
    truncate (stride (fun m => exp (-(m*w))*g m) q r) 0 k

lemma AxisTrace.predict (v : AxisTrace f) (b : 0 ≤ w) (p : 0 < u) (z : f u < u*w)
    (a : u+2*k*r ≤ q) (e : 0 ≤ ε)
    (h : ∀ j, j ≤ 2*k → |exp (f (q+j*r)) - g (q+j*r)| ≤ ε) :
    |exp (f (q+3*k*r)) - ShortTrace.predict g w q r k| ≤
      exp ((q+3*k*r:ℕ)*w) * ((1/2)^k + ε*32^k) := by
  let X := fun m : ℕ => exp (f m - m*w)
  let Y := fun m : ℕ => exp (-(m*w))*g m
  have g₀ : X u < 1 := exp_lt_one_iff.mpr (sub_neg.mpr z)
  have t := (v w).stride_error p g₀ a
  have x (j) (d : j ≤ 2*k) : |stride X q r j - stride Y q r j| ≤ ε := by
    unfold stride X Y
    rw [sub_eq_neg_add (f _),exp_add,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (exp_le_one_iff.mpr
      (neg_nonpos.mpr (by positivity)))).trans (h j d)
  have u₁ := (abs_sub_le (X (q+3*k*r)) (truncate (stride X q r) 0 k)
    (truncate (stride Y q r) 0 k)).trans (add_le_add t (truncate_noise e x))
  have j (m : ℕ) : exp (f m) = exp (m*w)*X m := by
    unfold X
    rw [← exp_add,add_sub_cancel]
  rw [j,ShortTrace.predict,← mul_sub,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left u₁ (exp_pos _).le

end
end YMCS.Torus.ShortTrace
