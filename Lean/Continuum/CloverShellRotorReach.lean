import CloverShellRotorWeight
/-! Pay a single weight ratio for a supported multiplier, independent of its degree. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

lemma Local.weighted (u : Local S p f) (μ : Measure (ι → E)) (A : Finset ι)
    (z : 1 ≤ r) (h : ∀ j ∈ S, w j ≤ r*d) : Weighted μ A w d f (2^S.card*p*r) := by
  have a := u.price μ A
  refine ⟨a.mono (le_mul_of_one_le_right a.nn z),?_⟩
  intro W M w₀ m v T q g t b y k i
  have e : 0 ≤ r := zero_le_one.trans z
  have o := le_mul_of_one_le_left y z
  have l : ∀ j ∈ S ∪ T, w j ≤ r*b := by
    intro j n
    rcases mem_union.mp n with n|n
    · exact (h j n).trans (mul_le_mul_of_nonneg_left k e)
    exact (i j n).trans o
  have x : (S ∪ T) ∩ A ⊆ S ∪ (T ∩ A) := by intro j; simp; tauto
  have n := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    ((card_le_card x).trans (card_union_le _ _))
  simp only [Pi.mul_apply,mul_assoc]
  apply (v (u.mul t) (r*b) (y.trans o) (k.trans o) l).trans
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left n m) (mul_nonneg u.nn t.nn)) (y.trans o)).trans_eq
      (by rw [pow_add]; ring)

lemma Weighted.const (μ : Measure (ι → E)) (A : Finset ι) (w : ι → ℝ) (d : ℝ) (z : ℂ) :
    Weighted μ A w d (fun _ => z) ‖z‖ := by
  have h : Local (∅ : Finset ι) ‖z‖ (fun _ : ι → E => z) :=
    ⟨norm_nonneg _,measurable_const,fun _ => le_rfl,fun _ _ _ => rfl⟩
  simpa using h.weighted μ A (w := w) (d := d) le_rfl (by simp)

end YMCS.Marked.Patch
end
