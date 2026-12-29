import MirrorWeighted
/-!
# Factorial moments of prescribed physical plaquette energies at any signed level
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

variable {c D r : ℝ} {a : ℝ → ℝ}
open Layer

theorem envelope (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Funded N β k D c)
    (z : 0 < r) (v : Continuous a) (l : ∀ x, 0 ≤ a x)
    (g : ∀ x, 0 ≤ x → a x ≤ r * exp (β/2*x))
    (L : List (Layer N i)) (F : Sources N) (S : Finset (Place N)) :
    ‖expectation β k (fun U => (Layer.eval L U * F.eval U) *
      ↑(∏ e ∈ S, a (mark true e U)))‖ ≤ (exp c * r)^S.card := by
  have u : Charge β (c + (-(c + log r))) a := by
    refine ⟨v,l,fun x j => (g x j).trans_eq ?_⟩
    rw [show β/2*x - (c + -(c + log r)) = log r + β/2*x by ring,
      Real.exp_add,Real.exp_log z]
  have q := u.bound d p b w L F S
  rwa [neg_mul,neg_neg,mul_comm _ (S.card:ℝ),Real.exp_nat_mul,Real.exp_add,Real.exp_log z] at q

lemma factorial_price (b : 0 < β) (m : ℕ) (h : 0 ≤ x) :
    x^m ≤ (m.factorial * (2/β)^m) * exp (β/2*x) := by
  have u := Real.pow_div_factorial_le_exp _ (show 0 ≤ β/2*x by positivity) m
  rw [div_le_iff₀ (by positivity : (0:ℝ) < m.factorial)] at u
  have e := mul_le_mul_of_nonneg_left u (show 0 ≤ (2/β)^m by positivity)
  rw [← mul_pow,show 2/β * (β/2*x) = x by field_simp] at e
  exact e.trans_eq (by ring)

theorem moments (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Funded N β k D c)
    (m : ℕ) (L : List (Layer N i)) (F : Sources N) (S : Finset (Place N)) :
    ‖expectation β k (fun U => (Layer.eval L U * F.eval U) *
      ↑(∏ e ∈ S, (mark true e U)^m))‖ ≤
        (exp c * (m.factorial * (2/β)^m))^S.card := by
  have h : 0 < β := by linarith
  have u := envelope d p b w (show 0 < (m.factorial:ℝ) * (2/β)^m by positivity)
    (a:=fun x => (max x 0)^m) (by fun_prop) (fun x => by positivity)
    (fun x v => by rw [max_eq_left v]; exact factorial_price h _ v) L F S
  simpa only [max_eq_left (mark_nn _ _ _)] using u

theorem mean_defect (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β) (w : Funded N β k D c)
    (L : List (Layer N i)) (e : Place N) :
    ‖expectation β k (fun U => Layer.eval L U * (mark true e U:ℂ))‖ ≤
        2*exp c / β := by
  simpa [unitSources,Sources.eval,div_mul_eq_mul_div,mul_comm] using
    moments d p b w 1 L (unitSources N) {e}

#print axioms envelope
#print axioms factorial_price
#print axioms moments
#print axioms mean_defect

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
