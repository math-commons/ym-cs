import SchurReal

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}

/-! The equalities of the two squares fix the field uniquely on the
tree. First remove the harmonic ambiguity with the zeroth Fourier
mode of the full prediction, then use the tree paths. -/

lemma off_zero {C : Cov M} (hc : Positive C) {u v : Data M}
    (e : current C u = current C v) {p : Mode M} (hp : p ≠ 0) (i : Axis) :
    u p i - v p i = (shift C u p - shift C v p) * k p i := by
  have g := current_eq hc u hp i
  rw [e,current_eq hc v hp i] at g
  linear_combination -g

lemma zero_read {u : Angle (fine l M)} (β : ℝ) (i : Axis) :
    normalized (β/l.val) ((grid l M).full u) 0 i =
      ∑ p ∈ fiber l (0:Mode M), symbol l M p i * normalized β u p i := by
  rw [prediction_modes,show diffSymbol (0 : Mode M) i = 0 from congrFun (zero_k M) i,
    zero_mul,sub_zero]

lemma at_zero {C : Cov (fine l M)} (hc : Positive C) {β : ℝ}
    {u v : Angle (fine l M)}
    (e : current C (normalized β u) = current C (normalized β v))
    (fit : (grid l M).full u = (grid l M).full v) (i : Axis) :
    normalized β u 0 i = normalized β v 0 i := by
  have h := congrArg (fun w : Angle M => normalized (β/l.val) w 0 i) fit
  change normalized _ _ 0 i = normalized _ _ 0 i at h
  rw [zero_read,zero_read,← sub_eq_zero,← sum_sub_distrib] at h
  have mem : (0 : Mode (fine l M)) ∈ fiber l (0 : Mode M) :=
    mem_filter.mpr ⟨mem_univ _,fold_zero l M⟩
  rw [sum_eq_single_of_mem _ mem] at h
  · rw [← mul_sub,symbol_zero] at h
    have n : (l.val:ℂ) ≠ 0 := by exact_mod_cast l.property.ne'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (inv_ne_zero n))
  · intro p hp ne
    rw [← mul_sub,off_zero hc e ne,mul_left_comm,gradient_mode,
      (mem_filter.mp hp).2,zero_k]
    simp

lemma is_gradient {C : Cov (fine l M)} (hc : Positive C) {β : ℝ} (hb : 0 < β)
    {u v : Angle (fine l M)}
    (e : current C (normalized β u) = current C (normalized β v))
    (fit : (grid l M).full u = (grid l M).full v) :
    ∃ ψ, u = v + grad (Prediction.d (fine l M)) ψ := by
  obtain ⟨ψ,hψ⟩ := scalar hb (fun p => shift C (normalized β u) p - shift C (normalized β v) p)
  refine ⟨ψ,?_⟩
  apply (Function.LeftInverse.injective (g := inverse β) (f := normalized β)
    (inverse_normalized hb))
  funext p i
  rw [add,Pi.add_apply,Pi.add_apply,normalized_grad,hψ]
  by_cases hp : p = 0
  · subst p
    rw [at_zero hc e fit,show diffSymbol (0 : Mode (fine l M)) i = 0 from
      congrFun (zero_k _) i,zero_mul,add_zero]
  rw [← sub_eq_iff_eq_add',off_zero hc e hp,mul_comm]
  rfl

lemma grad_constant (ψ : Site M → ℂ) (hz : grad (Prediction.d M) ψ = 0) (x : Site M) :
    ψ x = ψ 0 := by
  let w := ordered (fun i => (x i).val) (fun _ => 0)
  have off : offset (Prediction.d M) w = x := by
    unfold w
    rw [ordered_offset]
    funext j
    simp only [zero_smul,sub_zero,Finset.sum_apply,Pi.smul_apply,Prediction.d]
    rw [sum_eq_single j]
    · rw [Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    · intro i _ ne
      rw [Pi.single_eq_of_ne (Ne.symm ne),smul_zero]
    · simp
  have t := telescope (Prediction.d M) 0 ψ 0 w
  rw [hz,add_zero,off,zero_add,eq_comm,add_eq_left,sub_eq_zero] at t
  exact t

lemma tree_rigid {u v : Angle (fine l M)} (hu : (grid l M).slice u)
    (hv : (grid l M).slice v) (fit : (grid l M).full u = (grid l M).full v)
    (ψ : Site (fine l M) → ℂ) (e : u = v + grad (grid l M).d ψ) : u = v := by
  rw [e,Grid.shifted,add_eq_left] at fit
  have eq (x : Site (fine l M)) : ψ x = ψ ((grid l M).corner 0) := by
    have a := hu x
    rw [e,telescope,(grid l M).reach,hv x,zero_add,sub_eq_zero] at a
    exact a.trans (grad_constant (ψ ∘ (grid l M).corner) fit _)
  rw [e]
  funext x i
  simp [grad,eq]

theorem unique {β τ : ℝ} (hb : 0 < β) (ht : 0 < τ) {C : Cov (fine l M)}
    (hc : Positive C) {a : Data M} {u v : Angle (fine l M)} (hu : (grid l M).slice u)
    (hv : (grid l M).slice v)
    (eu : quadratic β τ C a u = action (step l M τ C) a)
    (ev : quadratic β τ C a v = action (step l M τ C) a) : u = v := by
  obtain ⟨cu,pu⟩ := (equality ht hc β a u).mp eu
  obtain ⟨cv,pv⟩ := (equality ht hc β a v).mp ev
  have c := cu.trans cv.symm
  have fit : (grid l M).full u = (grid l M).full v := by
    have hbo : 0 < β / l.val := div_pos hb (Nat.cast_pos.mpr l.property)
    apply (Function.LeftInverse.injective (g := inverse (β/l.val)) (f := normalized (β/l.val))
      (inverse_normalized hbo))
    funext q i
    have t := congrFun (congrFun (pu.trans pv.symm) q) i
    unfold residual at t
    have s := congrArg (fun w : ℂ => w * (τ:ℂ)) t
    simp only [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr ht.ne')] at s
    linear_combination -s
  obtain ⟨ψ,hψ⟩ := is_gradient hc hb c fit
  exact tree_rigid hu hv fit ψ hψ

end
end YMCS.Torus.Schur
