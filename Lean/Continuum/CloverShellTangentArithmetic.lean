import CloverShellTangentContrast
/-! Price of linear combinations and products of marked outputs. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

lemma Price.constant (μ : Measure (ι → E)) (A : Finset ι) (z : ℂ) :
    Price μ A (fun _ => z) ‖z‖ := by
  have h : Local (∅ : Finset ι) ‖z‖ (fun _ : ι → E => z) :=
    ⟨norm_nonneg _,measurable_const,fun _ => le_rfl,fun _ _ _ => rfl⟩
  simpa using h.price μ A

lemma Price.add (u : Price μ A f p) (v : Price μ A g q) : Price μ A (f+g) (p+q) := by
  refine ⟨add_nonneg u.nn v.nn,u.meas.add v.meas,fun x =>
    (norm_add_le _ _).trans (add_le_add (u.bound x) (v.bound x)),?_⟩
  intro W M w z a S r H t
  rw [mul_add]
  simp only [Pi.add_apply,add_mul]
  change ‖∫ x, (W*f*H) x + (W*g*H) x ∂μ‖ ≤ _
  rw [integral_add (integrable_right (integrable_right w u.meas u.bound) t.meas t.bound)
    (integrable_right (integrable_right w v.meas v.bound) t.meas t.bound)]
  exact (norm_add_le _ _).trans ((add_le_add
    (u.acts w z a t) (v.acts w z a t)).trans_eq (by ring))

lemma Price.neg (u : Price μ A f p) : Price μ A (-f) p := by
  simpa [← Pi.neg_def,← Pi.one_def] using (Price.constant μ A (-1)).mul u

lemma Price.sub (u : Price μ A f p) (v : Price μ A g q) : Price μ A (f-g) (p+q) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

variable {α : Type*} {u : α → (ι → E) → ℂ} {b : α → ℝ}

lemma Price.fin (T : Finset α) (v : ∀ j ∈ T, Price μ A (u j) (b j)) :
    Price μ A (fun x => ∑ j ∈ T, u j x) (∑ j ∈ T, b j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Price.constant μ A 0
  | @insert i S a h =>
    simp only [sum_insert a]
    exact (v i (mem_insert_self _ _)).add (h fun j y => v j (mem_insert_of_mem y))

lemma Price.prods (T : Finset α) (v : ∀ j ∈ T, Price μ A (u j) (b j)) :
    Price μ A (fun x => ∏ j ∈ T, u j x) (∏ j ∈ T, b j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Price.constant μ A 1
  | @insert i S a h =>
    simp only [prod_insert a]
    exact (v i (mem_insert_self _ _)).mul (h fun j y => v j (mem_insert_of_mem y))

end YMCS.Marked.Patch
end
