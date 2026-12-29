import CloverShellTangentCharge
/-! Each clipped monomial acts on its stated support, uniformly on the entire product space. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

open YMCS.Vertices YMCS.CountableRows
variable {α : Type*} [Fintype ι] [NormedAddCommGroup E] [BorelSpace E]
    (V : Input ι α E ℂ) (P : Parameters)

lemma vertex_local (h : Row V P) (a : α) :
    Local (V.S a) (V.charge P a * factor P) (fun X => V.term P X a) := by
  let D := V.family P (fixed V P h)
  refine ⟨mul_nonneg (V.charge_nn P a) (factor_pos P).le,D.meas a,?_,?_⟩
  · intro X
    refine (V.term_bound P a X).trans (le_trans ?_ (discounted V P a))
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg P.tp.le _) (norm_nonneg _))
    have b (y : E) : Input.Q P y ≤ P.δ/P.t := D.top y
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      prod_le_prod (s := univ) (f := fun j => Input.Q P (X (V.loc a j)))
        (g := fun _ => P.δ/P.t) (fun _ _ => zero_le_one.trans (le_max_left _ _))
          (fun _ _ => b _)
  exact D.dep a

def touch (A : Finset ι) (i : ι) (a : α) :=
  if V.S a ⊆ A ∧ i ∈ V.S a then Real.exp (8*(V.S a).card) * V.charge P a else 0

omit [Fintype ι] [BorelSpace E] in
lemma touch_nonneg (A : Finset ι) (i : ι) (a : α) : 0 ≤ touch V P A i a := by
  unfold touch
  split
  · exact mul_nonneg (Real.exp_pos _).le (V.charge_nn P a)
  exact le_rfl

omit [Fintype ι] [BorelSpace E] in
lemma touch_bound (h : Row V P) (A : Finset ι) (i : ι) :
    Summable (touch V P A i) ∧ ∑' a, touch V P A i a ≤ P.C := by
  have b (F : Finset α) : ∑ a ∈ F, touch V P A i a ≤ P.C := by
    refine le_trans ?_ (h F i)
    rw [sum_filter]
    apply sum_le_sum
    intro a _
    unfold touch
    split_ifs <;> first | exact le_rfl | exact mul_nonneg (Real.exp_pos _).le (V.charge_nn P a) | tauto
  have u := summable_of_sum_le (touch_nonneg V P A i) b
  exact ⟨u,le_of_tendsto' u.hasSum b⟩

end YMCS.Marked.Patch
end
