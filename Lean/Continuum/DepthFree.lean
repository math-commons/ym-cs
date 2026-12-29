import DepthGap
/-! The actual Wilson covariance has a bounded first increment, uniformly
over periodic grids. Later increments contract by the square of the dilation.
The zero-mode convention is handled separately. -/
set_option autoImplicit false
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.Schur.Depth
open YMCS.TreeQuotient YMCS.Torus.Cells
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {p : Mode (fine l M)}

lemma alias_gap (f : p ∈ fiber l q) (hq : q ≠ 0) (i : Axis) :
    0 ≤ boxWeight l M p * wilson M q i -
      Complex.normSq (symbol l M p i) * wilson (fine l M) p i ∧
    boxWeight l M p * wilson M q i -
      Complex.normSq (symbol l M p i) * wilson (fine l M) p i ≤ 5 := by
  have hp := fiber_ne hq f
  have a := momentum_pos hp
  have b := momentum_pos hq
  have d : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
  let h := momentumSq q / ((l.val:ℝ)^2 * momentumSq p)
  have y := momentum_compare f
  have g : 0 < (l.val:ℝ)^2 * momentumSq p := by positivity
  have h₁ : boxWeight l M p ≤ h := (le_div_iff₀ g).mpr y.1
  have h₂ : h ≤ 1 := (div_le_one g).mpr y.2
  have v := weight_gap (box_nonneg l M p) (box_digit l M p i) (digit_le l M p i) h₁ h₂
  have u : 5*boxWeight l M p*(1-boxWeight l M p) ≤ 5*momentumSq q := calc
    _ ≤ 5*boxWeight l M p*((l.val:ℝ)^2*momentumSq p) :=
      mul_le_mul_of_nonneg_left (box_gap _ _ _) (by have := box_nonneg l M p; positivity)
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left y.1 (by norm_num)
  rw [wilson,wilson,if_neg hq,if_neg hp,symbol_exact]
  have e : boxWeight l M p * (momentumSq q)⁻¹ -
      digitWeight l M p i * boxWeight l M p ^ 4 / (l.val:ℝ)^2 * (momentumSq p)⁻¹ =
      (boxWeight l M p - digitWeight l M p i * boxWeight l M p^4 * h) / momentumSq q := by
    unfold h
    field_simp
  rw [e]
  exact ⟨div_nonneg v.1 b.le,(div_le_iff₀ b).mpr (v.2.trans u)⟩

lemma zero_alias (f : p ∈ fiber l (0 : Mode M)) (hp : p ≠ 0) (i : Axis) :
    Complex.normSq (symbol l M p i) = 0 := by
  have d : 0 < (l.val:ℝ) := by exact_mod_cast l.pos
  have g := (momentum_compare f).1
  rw [show momentumSq (0 : Mode M) = 0 by simp [momentumSq,zero_k]] at g
  have h := momentum_pos hp
  have e : boxWeight l M p = 0 := le_antisymm
    (nonpos_of_mul_nonpos_left g (by positivity)) (box_nonneg _ _ _)
  rw [symbol_exact,e]
  simp

lemma zero_step (l : ℕ+) (M : Shape) (τ : ℝ) (C : Cov (fine l M)) (i : Axis) :
    step l M τ C 0 i = τ + (1/(l.val:ℝ)^2)*C 0 i := by
  rw [step,sum_eq_single_of_mem 0
    (show (0 : Mode (fine l M)) ∈ fiber l (0 : Mode M) from
      mem_filter.mpr ⟨mem_univ _,fold_zero _ _⟩)]
  · rw [symbol_zero,map_inv₀,normSq_nat,one_div]
  intro p f hp
  rw [zero_alias f hp,zero_mul]

/-- The defect before adding the new noise is nonnegative. -/
theorem wilson_gap (l : ℕ+) (q : Mode M) (i : Axis) :
    0 ≤ wilson M q i - step l M 0 (wilson (fine l M)) q i ∧
    wilson M q i - step l M 0 (wilson (fine l M)) q i ≤ 5*(l.val:ℝ)^3 := by
  have d : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.pos
  by_cases h : q = 0
  · subst q
    rw [zero_step,wilson,wilson,if_pos rfl,if_pos rfl,zero_add,mul_one]
    have g : 1 ≤ (l.val:ℝ)^2 := one_le_pow₀ d
    have w : 1 ≤ (l.val:ℝ)^3 := one_le_pow₀ d
    exact ⟨sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one g |>.trans (by norm_num)),
      by linarith [show 0 ≤ 1/(l.val:ℝ)^2 by positivity]⟩
  rw [step,zero_add,← one_mul (wilson M q i),← sum_box l q,sum_mul,← sum_sub_distrib]
  refine ⟨sum_nonneg fun p f => (alias_gap f h i).1,?_⟩
  refine (sum_le_sum (fun p f => (alias_gap f h i).2)).trans ?_
  rw [sum_const,fiber_card,nsmul_eq_mul,Nat.cast_pow,mul_comm]

def firstCost (l : ℕ+) (τ : ℝ) : ℝ := |τ| + 5*(l.val:ℝ)^3

theorem first_step (l : ℕ+) (τ : ℝ) (q : Mode M) (i : Axis) :
    |step l M τ (wilson (fine l M)) q i - wilson M q i| ≤ firstCost l τ := by
  have v := wilson_gap l q i
  rw [step,zero_add] at v
  rw [step,firstCost,abs_le]
  constructor <;> linarith only [v,neg_le_abs τ,le_abs_self τ]

theorem step_contract (l : ℕ+) {C D : Cov (fine l M)} {E : ℝ}
    (e : 0 ≤ E) (b : ∀ p i, |C p i - D p i| ≤ E) (τ : ℝ) (q : Mode M) (i : Axis) :
    |step l M τ C q i - step l M τ D q i| ≤ (1/(l.val:ℝ)^2)*E := by
  rw [step,step,add_sub_add_left_eq_sub,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (sum_symbol l q i) e)
  rw [sum_mul]
  apply sum_le_sum
  intro p _
  rw [← mul_sub,abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (b p i) (Complex.normSq_nonneg _)

end
end YMCS.Torus.Schur.Depth
