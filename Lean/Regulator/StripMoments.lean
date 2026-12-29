import StripPrice
import Mathlib.Topology.Algebra.InfiniteSum.Order
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}

/-- z lists logarithms of strictly positive singular values.
Zero singular values are omitted. x is log of the p-norm. -/
def NormAt (z : I → ℝ) (p x : ℝ) :=
  HasSum (fun i => exp (p*z i)) (exp (p*x))

def UnitAt (z : I → ℝ) (p x : ℝ) :=
  ∀ F : Finset I, ∑ i ∈ F, exp (p*(z i-x)) ≤ 1

lemma NormAt.unit (u : NormAt z p x) : UnitAt z p x := by
  intro F
  simp_rw [mul_sub,exp_sub,div_eq_mul_inv,← sum_mul,← div_eq_mul_inv]
  exact (div_le_one (exp_pos _)).mpr (sum_le_hasSum F (fun i _ => (exp_pos _).le) u)

lemma UnitAt.small (u : UnitAt z p x) (h : 0 < p) (i : I) : z i ≤ x := by
  have t := u {i}
  rw [sum_singleton,exp_le_one_iff] at t
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right t h)

lemma UnitAt.raise (u : UnitAt z p x) (h : 0 < p) (v : p ≤ q) : UnitAt z q x := by
  intro F
  exact (sum_le_sum (fun i _ => exp_le_exp.mpr
    (mul_le_mul_of_nonpos_right v (sub_nonpos.mpr (u.small h i))))).trans (u F)

lemma NormAt.le (v : NormAt z p x) (h : 0 < p) (u : UnitAt z p y) : x ≤ y := by
  have b : ∀ F : Finset I, ∑ i ∈ F, exp (p*z i) ≤ exp (p*y) := by
    intro F
    have a := u F
    simp_rw [mul_sub,exp_sub,div_eq_mul_inv,← sum_mul,← div_eq_mul_inv] at a
    exact (div_le_one (exp_pos _)).mp a
  have t := le_of_tendsto v (Eventually.of_forall b)
  exact le_of_mul_le_mul_left (exp_le_exp.mp t) h

lemma exp_weight {w : ℝ} (l : 0 ≤ w) (r : w ≤ 1) (x y : ℝ) :
    exp (w*x+(1-w)*y) ≤ w*exp x + (1-w)*exp y := by
  let t := w*x+(1-w)*y
  have aux (z : ℝ) : (z-t+1)*exp t ≤ exp z := by
    exact (mul_le_mul_of_nonneg_right (add_one_le_exp (z-t)) (exp_pos _).le).trans_eq
      (by rw [← exp_add,sub_add_cancel])
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (aux x) l)
    (mul_le_mul_of_nonneg_left (aux y) (sub_nonneg.mpr r)))
  unfold t
  exact le_of_eq (by ring)

/-- Two adjacent even moments control any real Schatten exponent
in between. No non-integral number of lattice steps is used. -/
theorem even_interpolate (lo : NormAt z q x) (hi : NormAt z (q+2) y)
    (hq : 2 ≤ q) (l : q ≤ s) (u : s ≤ q+2) :
    UnitAt z s (weight s q*x+(1-weight s q)*y) := by
  let w := (q+2-s)/2
  have a : 0 ≤ w := by unfold w; linarith
  have b : w ≤ 1 := by unfold w; linarith
  have c : 0 < s := by linarith
  intro F
  have e (i : I) :
      s*(z i-(weight s q*x+(1-weight s q)*y)) =
      w*(q*(z i-x))+(1-w)*((q+2)*(z i-y)) := by
    unfold weight w
    field_simp
    ring
  simp_rw [e]
  refine (sum_le_sum (s := F) (fun i _ => exp_weight a b _ _)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have p := mul_le_mul_of_nonneg_left (lo.unit F) a
  have t := mul_le_mul_of_nonneg_left (hi.unit F) (sub_nonneg.mpr b)
  linarith only [p,t]

end
end YMCS.StripPrice
