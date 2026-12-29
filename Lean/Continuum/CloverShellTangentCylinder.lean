import CloverShellTangentRaw
/-! Signed integrals are tested against functions of sets of high positions. Only the intersection with the active sites costs anything. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

structure Local (S : Finset ι) (K : ℝ) (f : (ι → E) → ℂ) : Prop where
  nn : 0 ≤ K
  meas : Measurable f
  bound : ∀ x, ‖f x‖ ≤ K
  depends : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y

omit [LinearOrder ι] in
lemma Local.one : Local (∅ : Finset ι) 1 (1 : (ι → E) → ℂ) :=
  ⟨zero_le_one,measurable_const,by simp,fun _ _ _ => rfl⟩

lemma Local.mul (u : Local S p f) (v : Local T q g) : Local (S ∪ T) (p*q) (f*g) :=
  ⟨mul_nonneg u.nn v.nn,u.meas.mul v.meas,fun x => (norm_mul_le _ _).trans
    (mul_le_mul (u.bound x) (v.bound x) (norm_nonneg _) u.nn),
    fun x y a => congrArg₂ (· * ·) (u.depends x y fun j h => a j (mem_union_left _ h))
      (v.depends x y fun j h => a j (mem_union_right _ h))⟩

omit [LinearOrder ι] in
lemma Local.integrable [IsFiniteMeasure μ] (u : Local S p f) : Integrable f μ :=
  Integrable.of_bound u.meas.aestronglyMeasurable _ (Eventually.of_forall u.bound)

def Reads (μ : Measure (ι → E)) (A : Finset ι) (W : (ι → E) → ℂ) (M : ℝ) :=
  ∀ {S : Finset ι} {p : ℝ} {f : (ι → E) → ℂ}, Local S p f →
    ‖∫ x, W x * f x ∂μ‖ ≤ M * 2^(S ∩ A).card * p

structure Price (μ : Measure (ι → E)) (A : Finset ι) (H : (ι → E) → ℂ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  meas : Measurable H
  bound : ∀ x, ‖H x‖ ≤ K
  acts : ∀ {W : (ι → E) → ℂ} {M : ℝ}, Integrable W μ → 0 ≤ M → Reads μ A W M →
    Reads μ A (W*H) (M*K)

omit [LinearOrder ι] in
lemma integrable_right (w : Integrable W μ) (m : Measurable f) (b : ∀ x, ‖f x‖ ≤ p) :
    Integrable (W*f) μ := w.mul_bdd m.aestronglyMeasurable (Eventually.of_forall b)

end YMCS.Marked.Patch
end
