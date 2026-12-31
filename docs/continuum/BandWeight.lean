import GreenRange
/-!
# Multiplier estimates in units of one folded frequency shell
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson.Differences (extent extent_cost extent_zero)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

def mass (j : ℕ) (r : Mode m) := (stiffness r)^2 * band j r
def dyadic (j : ℕ) := (2:ℝ)^j
def atFreq (j : ℕ) (r : Mode m) := dyadic j * extent r / (m.val:ℝ)

lemma dyadic_pos (j : ℕ) : 0 < dyadic j := by unfold dyadic; positivity

lemma mass_bounds (j : ℕ) (r : Mode m) :
    0 ≤ mass j r ∧ mass j r ≤ 1 ∧ (atFreq j r)^8 * mass j r ≤ 2 * 12^4 := by
  obtain ⟨p,t⟩ := stiffness_range r
  have a := Shell.bounds (show 0 ≤ stiffness r / 12 by positivity) (by linarith) j
  have e : mass j r = (stiffness r / 12)^2 * (Shell.piece j).eval (stiffness r / 12) := by
    unfold mass band
    ring
  rw [e]
  refine ⟨a.1,a.2.1,?_⟩
  have z : (atFreq j r)^2 ≤ 4^j * stiffness r := by
    rw [atFreq,dyadic,div_pow,mul_pow,← pow_mul,mul_comm j,pow_mul]
    norm_num
    have b := mul_le_mul_of_nonneg_left (extent_cost r) (by positivity : 0 ≤ (4:ℝ)^j)
    rw [div_le_iff₀ (by positivity)]
    linarith only [b]
  have b := pow_le_pow_left₀ (sq_nonneg _) z 4
  rw [← pow_mul] at b
  refine (mul_le_mul_of_nonneg_right b a.1).trans ?_
  have d := a.2.2
  linarith only [d]

def polynomialCost : ℝ := 8 * 12^4

lemma rational_weight (j : ℕ) (r : Mode m) {q : ℕ} (hq : q ≤ 2) :
    (atFreq j r)^q * (1+atFreq j r)^2 * mass j r ≤ polynomialCost := by
  obtain ⟨a,b,d⟩ := mass_bounds j r
  have p : 0 ≤ atFreq j r := by unfold atFreq dyadic; positivity
  rcases le_total (atFreq j r) 1 with h|h
  · have e : (1+atFreq j r)^2 ≤ 4 := by nlinarith
    have f := mul_le_mul (pow_le_one₀ p h (n:=q)) e (sq_nonneg _) zero_le_one
    refine (mul_le_mul f b a (by norm_num)).trans ?_
    norm_num [polynomialCost]
  · have e : (1+atFreq j r)^2 ≤ 4*(atFreq j r)^2 := by nlinarith
    have f := mul_le_mul (pow_le_pow_right₀ h (by omega : q ≤ 6)) e
      (sq_nonneg _) (by positivity)
    have z := mul_le_mul_of_nonneg_right f a
    unfold polynomialCost
    linarith only [z,d]

lemma mode_majorant (r : Mode m) (h : r ≠ 0) (w : List Move) {q : ℕ} (j : ℕ)
    (l : w.length = 2+q) (hq : q ≤ 2) :
    ‖(band j r:ℂ) * multiplier w r‖ ≤ mass j r * ((m.val:ℝ) / extent r)^(2-q) := by
  have p := stiff_pos r h
  have z := (mass_bounds j r).1
  have a : 0 ≤ band j r := nonneg_of_mul_nonneg_right z (pow_pos p 2)
  have b : 0 < (extent r:ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mt (extent_zero _).mp p.ne')
  have g := extent_cost r
  have e : (extent r:ℝ) ≤ (m.val:ℝ) * √(stiffness r) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt p.le]
    exact g
  have k : (√(stiffness r))⁻¹ ≤ (m.val:ℝ) / extent r := by
    rw [inv_le_iff_one_le_mul₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ b,one_mul]
    exact e
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg a]
  refine (mul_le_mul_of_nonneg_left (multiplier_bound r w) a).trans ?_
  rw [l]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) k (2-q)) z)
  rw [inv_pow,← div_eq_mul_inv,eq_div_iff (by positivity),mul_assoc,← pow_add,
    show 2+q+(2-q) = 4 by omega,mass]
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul,Real.sq_sqrt p.le,mul_comm]

#print axioms mass_bounds
#print axioms rational_weight
#print axioms mode_majorant

end YMCS.Torus.ParityClover.Grid.Cube
end
