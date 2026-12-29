import MirrorPartition
/-!
# Rough plaquette suppression with arbitrary spectator layers and no volume penalty
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

open Layer

theorem suppression (d : EvenBox N) {D β r t : ℝ} {k : ℤ} {a : ℝ → ℝ}
    (p : Prices 1 D) (b : 1 ≤ β) (w : 0 ≤ margin β k)
    (h : t + toll k D β ≤ margin β k * r) (f : Bad a r)
    (L : List (Layer N i)) (F : Sources N) (S : Finset (Place N)) :
    ‖term β k a L F S‖ ≤ exp (-(t * S.card)) * ‖Z N β k‖ := by
  have e : t ≤ margin β k * r := (le_add_of_nonneg_right (toll_nn p b k)).trans h
  have z (s : Pattern N) : score β k true (boost t a) s ≤ ‖Z N β k‖ := by
    rw [scaled_score]
    have q := pattern_cost d f w (fun _ => Nat.cast_nonneg _) e (cover d p b h) s
    exact (mul_le_mul_of_nonneg_left q (exp_pos _).le).trans_eq
      (by rw [Real.exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne'])
  have q := strip (F:=F) d (a:=boost t a) (continuous_const.mul f.cont)
    (fun x => mul_nonneg (exp_pos _).le (f.lo x)) z (indicator S) (initial N) L
  rw [term_read,boost_term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at q
  rwa [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]

#print axioms suppression

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
