import GibbsDifference
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
variable {T : Type} {x y z w : T → ℝ} {u v : ℝ}

lemma prod_diff (s : Finset T)
    (a : ∀ k, |x k| ≤ 1) (b : ∀ k, |y k| ≤ 1)
    (d : ∀ k, |y k-x k| ≤ u) :
    |(∏ k ∈ s, y k)-(∏ k ∈ s, x k)| ≤ s.card*u := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s n ih =>
    rw [prod_insert n,prod_insert n,card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    have e : |∏ i ∈ s, x i| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => a i)
    rw [show ∀ p q r t : ℝ, p*q-r*t = p*(q-t)+(p-r)*t by intros; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (b k)).trans ih)
      ((mul_le_of_le_one_right (abs_nonneg _) e).trans (d k))).trans_eq ?_
    ring

/-- The mixed product difference uses only the two increments
from x. The fourth vertex may also be the opposite endpoint of a segment. -/
theorem prod_mixed (s : Finset T) (p : 0 ≤ u) (q : 0 ≤ v)
    (a : ∀ k, |x k| ≤ 1) (b : ∀ k, |y k| ≤ 1)
    (c : ∀ k, |z k| ≤ 1) (e : ∀ k, |w k| ≤ 1)
    (d : ∀ k, |y k-x k| ≤ u) (f : ∀ k, |z k-x k| ≤ v)
    (g : ∀ k, w k-y k = z k-x k) :
    |((∏ k ∈ s, w k)-(∏ k ∈ s, y k))-((∏ k ∈ s, z k)-(∏ k ∈ s, x k))| ≤
      (s.card:ℝ)^2*u*v := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s n ih =>
    rw [prod_insert n,prod_insert n,prod_insert n,prod_insert n,
      card_insert_of_notMem n,Nat.cast_add,Nat.cast_one]
    have id (W Y Z X : ℝ) :
        w k*W-y k*Y-(z k*Z-x k*X) = w k*(W-Y-(Z-X))+
          (z k-x k)*(Y-X)+(y k-x k)*(Z-X) := by
      rw [show w k = z k-x k+y k from sub_eq_iff_eq_add.mp (g k)]
      ring
    rw [id]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    rw [abs_mul,abs_mul,abs_mul]
    refine (add_le_add (add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) (e k)).trans ih)
      (mul_le_mul (f k) (prod_diff s a b d) (abs_nonneg _) q))
      (mul_le_mul (d k) (prod_diff s a c f) (abs_nonneg _) p)).trans ?_
    linarith only [mul_nonneg p q]

end YMCS.Gibbs
end
