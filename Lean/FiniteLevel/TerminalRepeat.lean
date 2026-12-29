import TerminalReading
/-!
# Comparing different shapes before integrating the real parameter
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

variable {c a b : ℕ → ℂ} {n : ℂ} {D R : ℝ} {d : ℕ}

def Steps (n : ℂ) (c a : ℕ → ℂ) (D : ℝ) (d : ℕ) :=
  ∀ i, i < d → ‖a i - (c i + n⁻¹ * a (i+1))‖ ≤ D

theorem steps_difference (p : Steps n c a D d) (q : Steps n c b D d)
    (hn : 2 ≤ ‖n‖) (hD : 0 ≤ D) (h : ‖a d - b d‖ ≤ R) :
    ‖a 0 - b 0‖ ≤ 4*D + ‖n⁻¹‖^d * R := by
  have k : ‖n⁻¹‖ ≤ 1/2 := by
    rw [norm_inv,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hn
  suffices ∀ j i : ℕ, i+j=d → ‖a i - b i‖ ≤ 4*D + ‖n⁻¹‖^j * R from
    this d 0 (Nat.zero_add _)
  intro j
  induction j with
  | zero =>
    intro i u
    have y : i = d := u
    rw [y,pow_zero,one_mul]
    linarith only [h,hD]
  | succ j ih =>
    intro i u
    have ih' := ih (i+1) (by omega)
    have e : a i - b i = (a i - (c i + n⁻¹ * a (i+1))) -
        (b i - (c i + n⁻¹ * b (i+1))) + n⁻¹ * (a (i+1) - b (i+1)) := by ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,pow_succ]
    refine (add_le_add ((norm_sub_le _ _).trans
      (add_le_add (p i (by omega)) (q i (by omega))))
      (mul_le_mul_of_nonneg_left ih' (norm_nonneg n⁻¹))).trans ?_
    linarith only [mul_le_mul_of_nonneg_right k hD]

theorem pair_readings (p : Steps n c a D d) (q : Steps n c b D d)
    (hn : 2 ≤ ‖n‖) (hD : 0 ≤ D) (ha : ‖a d‖ ≤ R) (hb : ‖b d‖ ≤ R) :
    ‖a 0 - b 0‖ ≤ 4*D + ‖n⁻¹‖^d * (2*R) := by
  apply steps_difference p q hn hD
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ha hb)

#print axioms steps_difference
#print axioms pair_readings

end YMCS.Terminal
