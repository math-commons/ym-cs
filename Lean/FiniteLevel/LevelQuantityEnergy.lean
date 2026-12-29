import LevelQuantityTotal
/-!
# Stationary normalization measured relative to the original origin
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
lemma gaussian (q : Vec ι) : ‖Station.energy q‖ ≤ (Fintype.card ι:ℝ) * (2*‖q‖^2) := by
  unfold Station.energy
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← card_univ,← sum_const]
  refine sum_le_sum fun i _ => ?_
  rw [Cut.quad,norm_div,Complex.norm_ofNat]
  have v := Cut.dot_le (q i) (q i)
  nlinarith [pow_le_pow_left₀ (norm_nonneg (q i)) (norm_le_pi_norm q i) 2]

theorem origin (h : ∀ i, bill T i ≤ ε) (u : ε ≤ 1) (hr : 0 < r)
    (hq : ‖q‖ ≤ r) {c D : ℂ}
    (eq : D = c + field q 0 + mass (expand T hq) (0-q)) :
    ‖c+Station.energy q-D‖ ≤ (Fintype.card ι:ℝ) * (3*‖q‖^2) := by
  rw [eq,show field q 0 = 0 by simp [field,Cut.dot],add_zero,zero_sub,
    add_sub_add_left_eq_sub]
  have y := bound_mass T h hq (-q) (by rw [norm_neg]; linarith)
  rw [norm_neg] at y
  refine (norm_sub_le _ _).trans ((add_le_add (gaussian q) y).trans ?_)
  have b := mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (Fintype.card ι)) u
  linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg ‖q‖)]

#print axioms gaussian
#print axioms origin

end Quantity

end YMCS.Level.PureGuard
