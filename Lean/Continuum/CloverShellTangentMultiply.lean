import CloverShellTangentCylinder
/-! A supported interaction pays for the sites it touches. Prices multiply under arbitrary insertions. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

lemma Price.mono (u : Price μ A H K) (h : K ≤ L) : Price μ A H L := by
  refine ⟨u.nn.trans h,u.meas,fun x => (u.bound x).trans h,?_⟩
  intro W M w m a S p f t
  exact (u.acts w m a t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h m) (by positivity)) t.nn)

lemma Price.mul (u : Price μ A f p) (v : Price μ A g q) : Price μ A (f*g) (p*q) := by
  refine ⟨mul_nonneg u.nn v.nn,u.meas.mul v.meas,fun x =>
    (norm_mul_le _ _).trans (mul_le_mul (u.bound x) (v.bound x) (norm_nonneg _) u.nn),?_⟩
  intro W M w m a
  rw [← mul_assoc,← mul_assoc]
  exact v.acts (integrable_right w u.meas u.bound) (mul_nonneg m u.nn) (u.acts w m a)

lemma Local.price (u : Local S p f) (μ : Measure (ι → E)) (A : Finset ι) :
    Price μ A f (2^S.card*p) := by
  refine ⟨mul_nonneg (by positivity) u.nn,u.meas,
    fun x => (u.bound x).trans (le_mul_of_one_le_left u.nn (one_le_pow₀ (by norm_num))),?_⟩
  intro W M w m a T q g v
  have h : (S ∪ T) ∩ A ⊆ S ∪ (T ∩ A) := by intro i; simp; tauto
  have d := (card_le_card h).trans (card_union_le _ _)
  simp only [Pi.mul_apply,mul_assoc]
  apply (a (u.mul v)).trans
  have e := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) d
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e m)
    (mul_nonneg u.nn v.nn)).trans_eq (by rw [pow_add]; ring)

end YMCS.Marked.Patch
end
