import ScreenBound
/-!
# Exponential suppression of any prescribed collection of rough plaquettes through all slice factors
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Layer
open LocalDet Near Vacuum.Forest

lemma boost_term (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (L : List (Layer N i)) (F : Sources N)
    (S : Finset (Place N)) (t : ℝ) :
    term β k (boost t a) L F S = ↑(exp (t * S.card)) * term β k a L F S := by
  unfold term
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [boost,prod_mul_distrib,prod_const,← Real.exp_nat_mul,mul_comm (S.card:ℝ) t,
    Complex.ofReal_mul]
  ring

theorem suppression (d : EvenBox N) {D β u r t : ℝ} {k : ℤ} {a : ℝ → ℝ}
    (p : Prices 1 D) (v : Radius N β k u) (b : 0 ≤ β) (w : 0 ≤ margin β k)
    (h : t + tax k D u ≤ margin β k * r) (f : Bad a r)
    (L : List (Layer N i)) (F : Sources N) (S : Finset (Place N)) :
    ‖term β k a L F S‖ ≤ exp (-(t * S.card)) * ‖Z N β k‖ := by
  have e : t ≤ margin β k * r := (le_add_of_nonneg_right (tax_nn p v)).trans h
  have z (s : Pattern N) : score β k true (boost t a) s ≤ ‖Z N β k‖ := by
    rw [scaled_score]
    have q := pattern_cost d f w (fun _ => Nat.cast_nonneg _) e (pay d p v b h) s
    exact (mul_le_mul_of_nonneg_left q (exp_pos _).le).trans_eq
      (by rw [Real.exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne'])
  have q := strip (F:=F) d (a:=boost t a) (continuous_const.mul f.cont)
    (fun x => mul_nonneg (exp_pos _).le (f.lo x)) z (indicator S) (initial N) L
  rw [term_read,boost_term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at q
  rwa [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]

#print axioms boost_term
#print axioms suppression
end Layer

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
