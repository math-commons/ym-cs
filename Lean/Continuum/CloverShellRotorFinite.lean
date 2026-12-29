import CloverShellRotorGrid
/-! Finite sums and products at one fixed weight and floor. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}
lemma Weighted.add (u : Weighted μ A w d f p) (v : Weighted μ A w d g q) : Weighted μ A w d (f+g) (p+q) := by
  refine ⟨u.price.add v.price,?_⟩
  intro W M w₀ z a S r H t b y k l
  rw [mul_add]
  simp only [Pi.add_apply,add_mul]
  change ‖∫ x, (W*f*H) x + (W*g*H) x ∂μ‖ ≤ _
  rw [integral_add (integrable_right (integrable_right w₀ u.price.meas u.price.bound) t.meas t.bound)
    (integrable_right (integrable_right w₀ v.price.meas v.price.bound) t.meas t.bound)]
  exact (norm_add_le _ _).trans ((add_le_add
    (u.shift w₀ z a t b y k l) (v.shift w₀ z a t b y k l)).trans_eq (by ring))

variable {α : Type*} {u : α → (ι → E) → ℂ} {b : α → ℝ}

lemma Weighted.fin (T : Finset α) (v : ∀ j ∈ T, Weighted μ A w d (u j) (b j)) :
    Weighted μ A w d (fun x => ∑ j ∈ T, u j x) (∑ j ∈ T, b j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Weighted.const μ A w d 0
  | @insert i S a h =>
    simp only [sum_insert a]
    exact (v i (mem_insert_self _ _)).add (h fun j y => v j (mem_insert_of_mem y))

lemma Weighted.prods (T : Finset α) (v : ∀ j ∈ T, Weighted μ A w d (u j) (b j)) :
    Weighted μ A w d (fun x => ∏ j ∈ T, u j x) (∏ j ∈ T, b j) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Weighted.const μ A w d 1
  | @insert i S a h =>
    simp only [prod_insert a]
    exact (v i (mem_insert_self _ _)).mul (h fun j y => v j (mem_insert_of_mem y))


end YMCS.Marked.Patch
end
