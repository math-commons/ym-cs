import CloverShellRotorExponential
/-! Weighted operators up to equality almost everywhere on the physical window. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

lemma Weighted.neg (u : Weighted μ A w d f p) : Weighted μ A w d (-f) p := by
  simpa [← Pi.neg_def,← Pi.one_def] using (Weighted.const μ A w d (-1)).mul u

lemma Weighted.sub (u : Weighted μ A w d f p) (v : Weighted μ A w d g q) :
    Weighted μ A w d (f-g) (p+q) := by
  rw [sub_eq_add_neg]
  exact u.add v.neg

def LocPrice (μ : Measure (ι → E)) (A : Finset ι) (w : ι → ℝ) (d : ℝ) (f : (ι → E) → ℂ) (p : ℝ) :=
  ∃ g, Weighted μ A w d g p ∧ f =ᵐ[μ] g

lemma LocPrice.nn (u : LocPrice μ A w d f p) : 0 ≤ p := u.choose_spec.1.price.nn

lemma LocPrice.constant (μ : Measure (ι → E)) (A : Finset ι) (w : ι → ℝ) (d : ℝ) {z : ℂ} (h : ‖z‖ ≤ p) :
    LocPrice μ A w d (fun _ => z) p :=
  ⟨_,(Weighted.const μ A w d z).mono h,EventuallyEq.rfl⟩

lemma LocPrice.mono (u : LocPrice μ A w d f p) (h : p ≤ q) : LocPrice μ A w d f q :=
  ⟨_,u.choose_spec.1.mono h,u.choose_spec.2⟩

lemma LocPrice.mul (u : LocPrice μ A w d f p) (v : LocPrice μ A w d g q) : LocPrice μ A w d (f*g) (p*q) :=
  ⟨_,u.choose_spec.1.mul v.choose_spec.1,u.choose_spec.2.mul v.choose_spec.2⟩

lemma LocPrice.add (u : LocPrice μ A w d f p) (v : LocPrice μ A w d g q) : LocPrice μ A w d (f+g) (p+q) :=
  ⟨_,u.choose_spec.1.add v.choose_spec.1,u.choose_spec.2.add v.choose_spec.2⟩

lemma LocPrice.sub (u : LocPrice μ A w d f p) (v : LocPrice μ A w d g q) : LocPrice μ A w d (f-g) (p+q) :=
  ⟨_,u.choose_spec.1.sub v.choose_spec.1,u.choose_spec.2.sub v.choose_spec.2⟩

lemma LocPrice.neg (u : LocPrice μ A w d f p) : LocPrice μ A w d (-f) p :=
  ⟨_,u.choose_spec.1.neg,u.choose_spec.2.neg⟩


end YMCS.Marked.Patch
end
