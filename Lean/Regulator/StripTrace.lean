import StripMoments
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}

/-- Row and column estimates for absolute overlaps with the left
and right singular systems. Zeros in either system may be omitted. -/
structure Bessel (a : I → J → ℝ) : Prop where
  nn : ∀ i j, 0 ≤ a i j
  rows : ∀ i (F : Finset J), ∑ j ∈ F, (a i j)^2 ≤ 1
  cols : ∀ j (F : Finset I), ∑ i ∈ F, (a i j)^2 ≤ 1

lemma pair_row {F : Finset I} {v w : I → ℝ}
    (a : ∑ i ∈ F, (v i)^2 ≤ 1) (b : ∑ i ∈ F, (w i)^2 ≤ 1) :
    ∑ i ∈ F, v i * w i ≤ 1 := by
  have h : ∑ i ∈ F, 2*(v i*w i) ≤ ∑ i ∈ F, ((v i)^2+(w i)^2) :=
    sum_le_sum (fun i _ => by linarith only [sq_nonneg (v i-w i)])
  rw [sum_add_distrib,← mul_sum] at h
  linarith

variable {A B : I → J → ℝ}

lemma rows {f : I → ℝ} (a : Bessel A) (b : Bessel B) (n : ∀ i, 0 ≤ f i)
    (E : Finset I) (F : Finset J) :
    ∑ i ∈ E, ∑ j ∈ F, A i j * B i j * f i ≤ ∑ i ∈ E, f i := by
  refine sum_le_sum (fun i _ => ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (n i) (pair_row (a.rows i F) (b.rows i F))

lemma columns {f : J → ℝ} (a : Bessel A) (b : Bessel B) (n : ∀ i, 0 ≤ f i)
    (E : Finset I) (F : Finset J) :
    ∑ i ∈ E, ∑ j ∈ F, A i j * B i j * f j ≤ ∑ j ∈ F, f j := by
  rw [sum_comm]
  refine sum_le_sum (fun j _ => ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (n j) (pair_row (a.cols j E) (b.cols j E))

variable {v : I → ℝ} {u : J → ℝ}

/-- Log energies v of the empty strip and log singular values u
of the occupied strip. The last condition is domination by the
absolute double expansion, stated via finite rectangular sums. -/
structure StripTrace (v : I → ℝ) (u : J → ℝ) (s p : ℝ) where
  left : I → J → ℝ
  right : I → J → ℝ
  a : Bessel left
  b : Bessel right
  series : ∀ bound : ℝ, (∀ (E : Finset I) (F : Finset J),
    ∑ i ∈ E, ∑ j ∈ F, left i j * right i j * exp (u j + (s-1)*v i) ≤ bound) →
      exp p ≤ bound

lemma normalized_pair (h : 2 ≤ s) (x y u v : ℝ) :
    exp (u+(s-1)*v) ≤
    ((1/s)*exp (s*(u-x))+(1-1/s)*exp (s*(v-y))) * exp (x+(s-1)*y) := by
  have a : 0 < s := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (exp_weight (by positivity : 0 ≤ 1/s)
      ((div_le_one a).mpr (by linarith)) (s*(u-x)) (s*(v-y))) (exp_pos _).le)
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by field_simp; ring))

end
end YMCS.StripPrice
