import MirrorCharged
/-!
# Signed exponential envelopes with an arbitrary product of spatial spectators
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

variable {c D r t : ℝ} {a : ℝ → ℝ}
open Layer

theorem Charge.term_le (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Funded N β k D c) (v : Charge β (c+t) a) (L : List (Layer N i))
    (F : Sources N) (S : Finset (Place N)) :
    ‖term β k a L F S‖ ≤ exp (-(t*S.card)) * ‖Z N β k‖ := by
  have u := v.boosted
  have q := strip (F:=F) d u.cont u.lo (u.score_le d p b w) (indicator S) (initial N) L
  rw [term_read,boost_term,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at q
  rwa [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]

theorem Charge.bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Funded N β k D c) (v : Charge β (c+t) a) (L : List (Layer N i))
    (F : Sources N) (S : Finset (Place N)) :
    ‖expectation β k (fun U => (Layer.eval L U * F.eval U) *
      ↑(∏ e ∈ S, a (mark true e U)))‖ ≤ exp (-(t * S.card)) := by
  have z := (exp_pos _).trans_le (signed_tree d p (by linarith) k)
  rw [expectation,norm_div,div_le_iff₀ z]
  simp_rw [← mul_assoc]
  simpa only [Layer.term,← mul_assoc] using v.term_le d p b w L F S

theorem charged_flag (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Funded N β k D c) (h : c + t ≤ β/2*r) (u : Bad a r) (L : List (Layer N i))
    (F : Sources N) (S : Finset (Place N)) :
    ‖expectation β k (fun U => (Layer.eval L U * F.eval U) *
      ↑(∏ e ∈ S, a (mark true e U)))‖ ≤ exp (-(t * S.card)) := by
  refine Charge.bound d p b w ⟨u.cont,u.lo,fun x _ => ?_⟩ L F S
  rcases lt_or_ge x r with l|l
  · rw [u.zero x l]
    exact (exp_pos _).le
  exact (u.hi x).trans (Real.one_le_exp_iff.mpr (sub_nonneg.mpr
    (h.trans (mul_le_mul_of_nonneg_left l (by linarith)))))

#print axioms Charge.term_le
#print axioms Charge.bound
#print axioms charged_flag

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
