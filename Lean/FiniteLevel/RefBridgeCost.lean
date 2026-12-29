import RefPolynomial
/-! Perturbations of arbitrary size about a controlled background. Only the initial activities need a row bound. -/
noncomputable section
namespace YMCS.Wilson.Activity
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I]

variable {Z : Field I → ℂ} {K : I → I → ℂ} {b a : I → ℝ}
    (h : Rule Z K) (m : Budget K b a)
include h

omit [Fintype I] in
lemma mask_cap (i : I) (x : Field I) (hx : ∀ j, ‖x j‖ ≤ b j) (j : I) :
    ‖mask K i x j‖ ≤ b j := by
  rw [mask,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.cap i j)).trans (hx j)

include m

lemma initial_mask (i : I) (x : Field I) (hx : ∀ j, ‖x j‖ ≤ b j) :
    ‖Z (mask K i x)‖ ≤ ‖Z x‖ * Real.exp (a i) := by
  have u : Inside b univ x := fun j => ⟨hx j,by simp⟩
  have v : Inside b univ (mask K i x) := fun j => ⟨mask_cap h i x hx j,by simp⟩
  refine (absolute ((control h m univ).2 x _ u v)).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.exp_monotone (le_trans ?_ (m i))) (norm_nonneg _)
  apply sum_le_sum
  intro j _
  rw [mask,←sub_one_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx j) (norm_nonneg _))
    (Real.exp_pos _).le

theorem perturb (t : Finset I) (x y : Field I) (hx : ∀ i, ‖x i‖ ≤ b i)
    (eq : ∀ i ∉ t, y i = x i) :
    ‖Z y-Z x‖ ≤ ‖Z x‖*(Real.exp (cost a x y t)-1) := by
  induction t using Finset.induction_on generalizing x y with
  | empty =>
    have z : y=x := funext fun i => eq i (notMem_empty _)
    simp [z,cost]
  | @insert i t hi rec =>
    let u := Function.update y i (x i)
    have ui : u i = x i := Function.update_self ..
    have rest : ∀ j ∉ t, u j = x j := by
      intro j hj
      by_cases d : j=i
      · exact d.symm ▸ ui
      rw [show u j = y j from Function.update_of_ne d _ _,eq j (by simp [d,hj])]
    have s := rec x u hx rest
    have r := absolute (rec (mask K i x) (mask K i u) (mask_cap h i x hx)
      (fun j hj => by rw [mask,mask,rest j hj]))
    have c : cost a x u t = cost a x y t := by
      apply sum_congr rfl
      intro j hj
      rw [show u j = y j from Function.update_of_ne (by rintro rfl; exact hi hj) _ _]
    rw [c] at s
    have w : cost a (mask K i x) (mask K i u) t ≤ cost a x y t := by
      rw [← c]
      apply sum_le_sum
      intro j _
      rw [mask,mask,←mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (h.cap i j))
        (Real.exp_pos _).le
    have v := r.trans (mul_le_mul (initial_mask h m i x hx) (Real.exp_monotone w)
      (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le))
    have e := h.change i u y fun j d => (Function.update_of_ne d _ _).symm
    rw [ui] at e
    have step : ‖Z y - Z u‖ ≤ ‖y i-x i‖*(‖Z x‖*Real.exp (a i)*Real.exp (cost a x y t)) := by
      rw [e,add_sub_cancel_left,norm_mul]
      exact mul_le_mul_of_nonneg_left v (norm_nonneg _)
    have z : ‖Z y-Z x‖ ≤ ‖Z y-Z u‖+‖Z u-Z x‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (Z y-Z u) (Z u-Z x)
    have g := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (‖y i-x i‖*Real.exp (a i)))
      (mul_nonneg (norm_nonneg (Z x)) (Real.exp_pos (cost a x y t)).le)
    rw [show cost a x y (insert i t) = ‖y i-x i‖ * Real.exp (a i)+cost a x y t from
      sum_insert hi,Real.exp_add]
    linarith only [g,z,step,s]

#print axioms initial_mask
#print axioms perturb

end YMCS.Wilson.Activity
