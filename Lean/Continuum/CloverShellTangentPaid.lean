import CloverShellTangentRotation
/-! Operators defined only almost everywhere on the integration window. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

def Paid (μ : Measure (ι → E)) (A : Finset ι) (f : (ι → E) → ℂ) (p : ℝ) :=
  ∃ g, Price μ A g p ∧ f =ᵐ[μ] g

lemma Paid.nn (u : Paid μ A f p) : 0 ≤ p := u.choose_spec.1.nn

lemma Paid.constant (μ : Measure (ι → E)) (A : Finset ι) {z : ℂ} (h : ‖z‖ ≤ p) :
    Paid μ A (fun _ => z) p :=
  ⟨_,(Price.constant μ A z).mono h,EventuallyEq.rfl⟩

lemma Paid.mono (u : Paid μ A f p) (h : p ≤ q) : Paid μ A f q :=
  ⟨_,u.choose_spec.1.mono h,u.choose_spec.2⟩

lemma Paid.mul (u : Paid μ A f p) (v : Paid μ A g q) : Paid μ A (f*g) (p*q) :=
  ⟨_,u.choose_spec.1.mul v.choose_spec.1,u.choose_spec.2.mul v.choose_spec.2⟩

lemma Paid.add (u : Paid μ A f p) (v : Paid μ A g q) : Paid μ A (f+g) (p+q) :=
  ⟨_,u.choose_spec.1.add v.choose_spec.1,u.choose_spec.2.add v.choose_spec.2⟩

lemma Paid.sub (u : Paid μ A f p) (v : Paid μ A g q) : Paid μ A (f-g) (p+q) :=
  ⟨_,u.choose_spec.1.sub v.choose_spec.1,u.choose_spec.2.sub v.choose_spec.2⟩

lemma Paid.neg (u : Paid μ A f p) : Paid μ A (-f) p :=
  ⟨_,u.choose_spec.1.neg,u.choose_spec.2.neg⟩

variable [Fintype ι]

lemma Paid.integrate [IsProbabilityMeasure μ] (u : Paid μ univ f p) (a : Close μ W r)
    (z : 0 ≤ r) : ‖readAt μ W f‖ ≤ p ∧ ‖readAt μ W f - ∫ x, f x ∂μ‖ ≤ 8*r*p := by
  obtain ⟨g,v,t⟩ := u
  have d : readAt μ W f = readAt μ W g := by
    unfold readAt
    rw [integral_congr_ae (show (fun x => W x * f x) =ᵐ[μ] fun x => W x * g x from
      (EventuallyEq.refl _ W).mul t)]
  rw [d,integral_congr_ae t]
  exact ⟨a.price v,a.transfer z v⟩

end YMCS.Marked.Patch
end
