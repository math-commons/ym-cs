import RefActivity
/-! Complex deletion estimate, adapting the support induction in
ym-torus/verification/TwistAudit/SpliceCumulantGas.lean. -/
noncomputable section
namespace YMCS.Wilson.Activity
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
variable {I : Type} [Fintype I]

variable {Z : Field I → ℂ} {K : I → I → ℂ} {b a : I → ℝ}
    (h : Rule Z K) (m : Budget K b a)

include h m in
theorem control (s : Finset I) :
    (∀ x, Inside b s x → 0 < ‖Z x‖) ∧
    ∀ x y, Inside b s x → Inside b s y → ‖Z y-Z x‖ ≤ ‖Z x‖ * (Real.exp (cost a x y univ)-1) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have lift (x) (hx : Inside b s x) (i : I) (hi : i ∈ s) :
        0 < ‖Z x‖ ∧ 0 < ‖Z (mask K i x)‖ ∧ ‖Z (mask K i x)‖ ≤ Real.exp (a i)*‖Z x‖ := by
      let f := Function.update x i 0
      let g := mask K i x
      have u : Inside b (s.erase i) f := by
        intro j
        by_cases e : j = i
        · subst j
          simpa [f] using ((norm_nonneg _).trans (hx i).1)
        simpa [f,e] using hx j
      have v : Inside b (s.erase i) g := by
        intro j
        constructor
        · unfold g mask
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (h.cap i j)).trans (hx j).1
        intro hj
        by_cases e : j = i
        · simp [g,mask,e,h.diag]
        simp [g,mask,(hx j).2 (fun a => hj (mem_erase.mpr ⟨e,a⟩))]
      obtain ⟨p,q⟩ := ih (s.erase i) (erase_ssubset hi)
      have c : cost a f g univ + b i * Real.exp (a i) ≤ a i := by
        refine le_trans ?_ (m i)
        unfold cost
        rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add univ
          (fun j => ‖K i j-1‖ *b j*Real.exp (a j)) (mem_univ i)]
        simp only [g,f,mask,h.diag,Function.update_self,zero_mul,sub_zero,norm_zero,
          zero_sub,norm_neg,norm_one,one_mul,add_zero]
        apply add_le_add_left
        apply sum_le_sum
        intro j hj
        rw [Function.update_of_ne (mem_erase.mp hj).1,←sub_one_mul,norm_mul]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hx j).1
          (norm_nonneg _)) (Real.exp_pos _).le
      have z : ‖Z g‖ * Real.exp (b i * Real.exp (a i)) ≤ Real.exp (a i) * ‖Z f‖ := by
        refine (mul_le_mul_of_nonneg_right (absolute (q f g u v)) (Real.exp_pos _).le).trans ?_
        rw [mul_assoc,←Real.exp_add,mul_comm ‖Z f‖]
        exact mul_le_mul_of_nonneg_right (Real.exp_monotone c) (p f u).le
      have e : mask K i f = g := by
        funext j
        by_cases eq : j = i <;> simp [g,mask,f,eq,h.diag]
      have step := h.change i f x (fun j ne => (Function.update_of_ne ne _ _).symm)
      rw [e,show f i = 0 from Function.update_self ..,sub_zero] at step
      have r := one_move (p g v) z
        (mul_le_mul_of_nonneg_right (hx i).1 (Real.exp_pos _).le) step
      exact ⟨r.1,p g v,r.2⟩
    have pos (x) (hx : Inside b s x) : 0 < ‖Z x‖ := by
      by_cases e : s.Nonempty
      · obtain ⟨i,hi⟩ := e
        exact (lift x hx i hi).1
      have q : x=0 := funext fun i => (hx i).2 (fun hi => e ⟨i,hi⟩)
      rw [q,h.empty]; norm_num
    refine ⟨pos,?_⟩
    have walk (t : Finset I) (x y) (hx : Inside b s x) (hy : Inside b s y)
        (o : ∀ i ∉ t, y i = x i) : ‖Z y-Z x‖ ≤ ‖Z x‖ * (Real.exp (cost a x y t)-1) := by
      induction t using Finset.induction_on generalizing x with
      | empty =>
        have eq : y=x := funext fun i => o i (notMem_empty _)
        simp [eq,cost]
      | @insert i t hi rec =>
        let u := Function.update x i (y i)
        have hu : Inside b s u := by
          intro j
          by_cases e : j=i
          · subst j; simpa [u] using hy i
          simpa [u,e] using hx j
        have a₁ : ‖Z u-Z x‖ ≤ ‖Z x‖ * (Real.exp (‖y i-x i‖ * Real.exp (a i))-1) := by
          by_cases hs : i ∈ s
          · obtain ⟨px,_,w⟩ := lift x hx i hs
            have e := h.change i x u fun j ne => Function.update_of_ne ne _ _
            rw [show u i = y i from Function.update_self ..] at e
            rw [e,add_sub_cancel_left,norm_mul]
            have l := mul_le_mul_of_nonneg_left
              (Real.add_one_le_exp (‖y i-x i‖ * Real.exp (a i))) px.le
            linarith only [l,mul_le_mul_of_nonneg_left w (norm_nonneg (y i-x i))]
          have eq : y i=x i := (hy i).2 hs |>.trans ((hx i).2 hs).symm
          simp [u,eq]
        have a₂ : ∀ j ∉ t, y j = u j := by
          intro j hj
          by_cases e : j = i
          · simp [e,u]
          rw [o j (by simp [e,hj])]
          exact (Function.update_of_ne e _ _).symm
        have q : cost a u y t = cost a x y t := by
          apply sum_congr rfl
          intro j hj
          have ne : j ≠ i := by rintro rfl; exact hi hj
          simp [u,ne]
        have v := rec u hu a₂
        rw [q] at v
        have z : 0 ≤ cost a x y t :=
          sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
        simpa only [cost,sum_insert hi] using chain a₁ v z
    exact fun x y hx hy => walk univ x y hx hy fun i out => False.elim (out (mem_univ i))

#print axioms control
end YMCS.Wilson.Activity
