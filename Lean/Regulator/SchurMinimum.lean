import SchurStep

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! A witness to equality for the tree problem. A bare constant is not
selected by the transverse force. It is chosen to fit the constant part
of the coarse data. All nonzero aliases above the zero character have
zero representative. -/

def representative (l : ℕ+) (C : Cov (fine l M)) (a z : Data M) :
    Data (fine l M) := fun p i =>
  if p = 0 then (l.val:ℂ) * a 0 i else C p i * pull l z p i

lemma response {C : Cov (fine l M)} (hc : Positive C)
    (a : Data M) {z : Data M} (hz : Horizontal z) :
    current C (representative l C a z) = pull l z := by
  refine current_fit hc _ (pull_horizontal hz l) (fun p hp => ⟨0,fun i => ?_⟩)
  simp [representative,hp]

lemma predicted_zero (l : ℕ+) (C : Cov (fine l M))
    (a : Data M) {z : Data M} (hz : Horizontal z) (i : Axis) :
    ∑ p ∈ fiber l (0 : Mode M), symbol l M p i * representative l C a z p i = a 0 i := by
  have mem : (0 : Mode (fine l M)) ∈ fiber l (0 : Mode M) :=
    mem_filter.mpr ⟨mem_univ _,fold_zero l M⟩
  rw [sum_eq_single_of_mem _ mem]
  · rw [symbol_zero,representative,if_pos rfl]
    rw [inv_mul_cancel_left₀ (by exact_mod_cast l.property.ne' : (l.val:ℂ) ≠ 0)]
  · intro p hp ne
    simp [representative,ne,pull,(mem_filter.mp hp).2,hz.1]

lemma predicted_nonzero (l : ℕ+) (C : Cov (fine l M)) (τ : ℝ)
    (a z : Data M) {q : Mode M} (hq : q ≠ 0) (i : Axis) :
    ∑ p ∈ fiber l q, symbol l M p i * representative l C a z p i =
      ((step l M τ C q i : ℂ) - τ) * z q i := by
  rw [step,Complex.ofReal_add,add_sub_cancel_left,Complex.ofReal_sum,sum_mul]
  refine sum_congr rfl (fun p hp => ?_)
  rw [representative,if_neg (fiber_ne hq hp),pull,(mem_filter.mp hp).2,Complex.ofReal_mul,
    ← Complex.mul_conj]
  ring

lemma predicted (l : ℕ+) {C : Cov (fine l M)} {τ : ℝ}
    (hc : Positive C) (ht : 0 < τ) (a : Data M) (q : Mode M) (i : Axis) :
    let T := step l M τ C
    let z := current T a
    (∑ p ∈ fiber l q, symbol l M p i * representative l C a z p i) +
      k q i * shift T a q = a q i - τ * z q i := by
  intro T z
  by_cases hq : q = 0
  · subst q
    have hz : Horizontal z := horizontal (pos_step ht hc) a
    rw [predicted_zero l C a hz i,hz.1,zero_k]
    simp
  rw [predicted_nonzero l C τ a z hq i,sub_mul]
  change (T q i:ℂ) * current T a q i - _ + _ = _
  rw [current_eq (pos_step ht hc) a hq]
  ring

/-- Both fitted equations hold on a single site field in the actual
tree frame, without assuming stationarity, invertibility of the
compressed Hessian, or a lower bound on the periods. -/
theorem attained {β τ : ℝ} (hb : 0 < β) (ht : 0 < τ)
    {C : Cov (fine l M)} (hc : Positive C) (a : Data M) :
    ∃ v : Angle (fine l M), (grid l M).slice v ∧
      quadratic β τ C a v = action (step l M τ C) a := by
  let T := step l M τ C
  let z := current T a
  have hz : Horizontal z := horizontal (pos_step ht hc) a
  let U := inverse β (representative l C a z)
  have hu : normalized β U = representative l C a z := normalized_inverse hb _
  have hbo : 0 < β / l.val := div_pos hb (Nat.cast_pos.mpr l.property)
  obtain ⟨ψ,hψ⟩ := scalar hbo (shift T a)
  obtain ⟨v,hv,cv,pv⟩ := (grid l M).fit U ψ
  refine ⟨v,hv,(equality ht hc β a v).mpr ⟨?_,?_⟩⟩
  · rw [same_faces hc β (show curl (Prediction.d _) v = curl (Prediction.d _) U from cv),hu]
    exact response hc a hz
  · funext q i
    rw [residual,pv,add,Pi.add_apply,Pi.add_apply,normalized_aliases,hu]
    change (a q i - ((_ : ℂ) + normalized (β/l.val) (grad (Prediction.d M) ψ) q i)) /
      (τ:ℂ) = z q i
    rw [normalized_grad,hψ]
    change (a q i - ((_ : ℂ) + k q i * shift (step l M τ C) a q)) / (τ:ℂ) = _
    rw [predicted l hc ht a q i,sub_sub_cancel,mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr ht.ne')]

theorem minimum {β τ : ℝ} (hb : 0 < β) (ht : 0 < τ) {C : Cov (fine l M)}
    (hc : Positive C) (a : Data M) :
    IsLeast {r | ∃ v : Angle (fine l M), (grid l M).slice v ∧
      quadratic β τ C a v = r} (action (step l M τ C) a) := by
  refine ⟨attained hb ht hc a,?_⟩
  rintro _ ⟨v,_,rfl⟩
  exact bound ht hc β a v

end
end YMCS.Torus.Schur
