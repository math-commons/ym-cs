import ExteriorStable
import LevelPeel
import LevelReal
/-! Two independent thermal draws. Their probability of differing controls
every excited state and improves quadratically when the time doubles. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

variable {f : ℝ → ℝ} {X : ℕ → ℝ}

def miss (f : ℝ → ℝ) (t : ℝ) := 1 - exp (f (2*t) - 2*f t)

lemma miss_id (f : ℝ → ℝ) (t : ℝ) :
    exp (f (2*t)) = exp (f t)^2 * (1-miss f t) := by
  rw [miss,sub_sub_cancel,sq,← exp_add,← exp_add]
  ring_nf

lemma top_plus (w : HeatList f X) (ht : 0 < t) :
    X 0 ^ t + rest X 1 t = exp (f t) := by
  simpa using w.sides 1 ht

lemma rest_nn (w : HeatList f X) (r : ℕ) (t : ℝ) : 0 ≤ rest X r t :=
  tsum_nonneg fun _ => rpow_nonneg (w.1 _) _

lemma rest_square (w : HeatList f X) (ht : 0 < t) (r : ℕ) :
    rest X r (2*t) ≤ (rest X r t)^2 := by
  rw [sq]
  refine hasSum_le (f := fun i => X (i+r) ^ (2*t))
    (fun i => ?_) (w.rest_sum r (show 0 < 2*t by positivity)).hasSum
      ((w.rest_sum r ht).hasSum.mul_right (rest X r t))
  rw [two_mul,Real.rpow_add_of_nonneg (w.1 _) ht.le ht.le]
  exact mul_le_mul_of_nonneg_left
    ((w.rest_sum r ht).le_tsum i (fun j _ => rpow_nonneg (w.1 _) _))
    (rpow_nonneg (w.1 _) _)

lemma rest_linear (w : HeatList f X) (ht : 0 < t) :
    rest X 1 t ≤ exp (f t) * miss f t := by
  have q : exp (f (2*t)) ≤ X 0 ^ t * exp (f t) := by
    refine hasSum_le (fun i => ?_) (w.2.2 _ (by positivity : 0 < 2*t))
      ((w.2.2 t ht).mul_left (X 0 ^ t))
    rw [two_mul,Real.rpow_add_of_nonneg (w.1 _) ht.le ht.le]
    exact mul_le_mul_of_nonneg_right
      (rpow_le_rpow (w.1 i) (w.2.1 (Nat.zero_le i)) ht.le) (rpow_nonneg (w.1 _) _)
  rw [miss_id] at q
  apply le_of_mul_le_mul_left _ (exp_pos (f t))
  linarith only [q,congrArg (fun z => exp (f t)*z) (top_plus w ht)]

lemma miss_nn (w : HeatList f X) (ht : 0 < t) : 0 ≤ miss f t := by
  apply nonneg_of_mul_nonneg_right ((rest_nn w 1 _).trans (rest_linear w ht)) (exp_pos _)

lemma miss_upper (w : HeatList f X) (ht : 0 < t) :
    exp (f t) * miss f t ≤ 2 * rest X 1 t := by
  have e := top_plus w ht
  have u := top_plus w (show 0 < 2*t by positivity)
  rw [two_mul,Real.rpow_add_of_nonneg (w.1 _) ht.le ht.le] at u
  rw [← two_mul t,miss_id] at u
  apply le_of_mul_le_mul_left _ (exp_pos (f t))
  nlinarith only [u,rest_nn w 1 (2*t),sq_nonneg (rest X 1 t),
    congrArg (fun z => z^2) (show X 0 ^ t = exp (f t) - rest X 1 t by linarith)]

theorem cooled (w : HeatList f X) (ht : 0 < t) (h : miss f t ≤ 1/2) :
    miss f (2*t) ≤ 4 * (miss f t)^2 := by
  have v := miss_upper w (show 0 < 2*t by positivity)
  rw [miss_id f t] at v
  have u := pow_le_pow_left₀ (rest_nn w 1 t) (rest_linear w ht) 2
  rw [mul_pow] at u
  have a := mul_le_mul_of_nonneg_right h
    (mul_nonneg (sq_nonneg (exp (f t))) (miss_nn w (by positivity : 0 < 2*t)))
  apply le_of_mul_le_mul_left _ (pow_pos (exp_pos (f t)) 2)
  linarith only [u,v,a,rest_square w ht 1]

end Exterior
end YMCS.Five
end
