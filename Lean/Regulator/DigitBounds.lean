import PrincipalMode

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


open Real

open AliasStrip

lemma digit_unit (l : ℕ+) (p : Mode M) (i : Axis) :
    ‖digit l.val (momenta p i)‖ ≤ 1 := by
  have hn : (0:ℝ) < l.val := by exact_mod_cast l.property
  rw [digit,norm_div,Complex.norm_natCast,div_le_iff₀ hn,one_mul,character]
  exact (norm_sum_le _ _).trans (by simp [norm_pow,p.norm_apply])

lemma digit_large {p : Mode M} (h : ∀ j, (l.val:ℝ) * |freq p j| ≤ π) (i : Axis) :
    1/2 ≤ ‖digit l.val (momenta p i)‖ := by
  apply le_trans _ (principal l.val (by exact_mod_cast l.property) (freq p i) (h i))
  rw [le_div_iff₀ pi_pos]
  linarith [pi_lt_four]

lemma ratio (p : Mode (fine l M)) (i : Axis) :
    ‖k (foldMode l M p) i‖ = ‖digit l.val (momenta p i)‖ * (l.val * ‖k p i‖) := by
  have e := digit_geom l.val (momenta p i)
  rw [character] at e
  rw [k,diffSymbol,folded]
  exact e.symm

theorem coarse_small (p : Mode (fine l M)) :
    momentumSq (foldMode l M p) ≤ l.val^2 * momentumSq p := by
  unfold momentumSq
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,ratio,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (by positivity)
    (digit_unit _ _ _)) _

theorem principal_large (p : Mode (fine l M)) (h : ∀ j, (l.val:ℝ) * |freq p j| ≤ π) :
    l.val^2 * momentumSq p ≤ 4 * momentumSq (foldMode l M p) := by
  unfold momentumSq
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,ratio,← mul_pow]
  have e := pow_le_pow_left₀ (show 0 ≤ (1/2:ℝ) * (l.val * ‖k p i‖) by positivity)
    (mul_le_mul_of_nonneg_right (digit_large h i) (by positivity)) 2
  linarith

theorem principal_symbol (p : Mode (fine l M)) (h : ∀ j, (l.val:ℝ) * |freq p j| ≤ π)
    (i : Axis) : (1/2:ℝ)^26 ≤ l.val^2 * Complex.normSq (symbol l M p i) := by
  have lo (j) : 1/2 ≤ ‖digit l.val (-momenta p j)‖ := by
    rw [show -momenta p j = -(freq p j:ℂ) from rfl,← conjugate_digit,RCLike.norm_conj]
    exact digit_large h _
  have sp : (1/2:ℝ)^13 ≤ l.val * ‖symbol l M p i‖ := by
    have n : (l.val:ℝ) ≠ 0 := by exact_mod_cast l.property.ne'
    rw [actual_symbol,IntervalSymbol.symbol,norm_div,Complex.norm_natCast,
      mul_div_cancel₀ _ n,norm_mul,norm_pow,norm_prod]
    have hprod := prod_le_prod (s := univ)
      (f := fun _ : Axis => (1/2:ℝ)*(1/2)) (fun _ _ => by norm_num)
      (fun j _ => (mul_le_mul (digit_large h j) (lo j) (by norm_num) (by positivity)).trans_eq
        (norm_mul _ _).symm)
    simp only [prod_const,card_univ,show Fintype.card Axis = 3 by simp [Axis]] at hprod
    exact le_trans (by norm_num : (1/2:ℝ)^13 ≤ 1/2*((1/2* (1/2))^3)^2)
      (mul_le_mul (digit_large h i) (pow_le_pow_left₀ (by norm_num) hprod 2)
        (sq_nonneg _) (by positivity))
  rw [Complex.normSq_eq_norm_sq,← mul_pow,show 26 = 13*2 from rfl,pow_mul]
  exact pow_le_pow_left₀ (by norm_num) sp 2

lemma momentum_cap (p : Mode M) : momentumSq p ≤ 12 := by
  have e (i) : Complex.normSq (k p i) ≤ 4 := by
    rw [Complex.normSq_eq_norm_sq,k,diffSymbol]
    have a := norm_sub_le (p (Prediction.d M i)) (1:ℂ)
    rw [norm_one,p.norm_apply] at a
    exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans (by norm_num)
  exact (sum_le_sum (fun i _ => e i)).trans (by norm_num [Axis])

end
end YMCS.Torus.Schur
