import CloverShellCascadeRemote
/-! Express the connected moment as a single product centered at the same signed expectation. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

variable {w : ι → ℝ} {d b : ℝ}

omit [LinearOrder ι] in
lemma subtract_product (h : Integrable (W*g) μ) (u : Integrable (W*(f*g)) μ) :
    connected μ W f g = readAt μ W (fun x => (f x - readAt μ W f)*g x) := by
  have e : (fun x => W x * ((f x - readAt μ W f)*g x)) =
      fun x => (W*(f*g)) x - readAt μ W f * (W*g) x := by
    funext x
    simp only [Pi.mul_apply]
    ring
  conv => rhs; rw [readAt]
  rw [connected,e,
    integral_sub u (h.const_mul _),integral_const_mul,sub_div,mul_div_assoc]
  rfl

lemma LocPrice.right (h : Integrable W μ) (a : LocPrice μ A w d f p) :
    Integrable (W*f) μ := by
  obtain ⟨g,v,t⟩ := a
  exact (integrable_right h v.price.meas v.price.bound).congr
    ((EventuallyEq.refl _ W).mul t.symm)

lemma LocPrice.subtract {v : ι → ℝ} (h : Integrable W μ) (a : LocPrice μ A w d f p)
    (b₀ : LocPrice μ A v b g q) :
    connected μ W f g = readAt μ W (fun x => (f x - readAt μ W f)*g x) := by
  apply subtract_product (b₀.right h)
  rw [← mul_assoc]
  exact b₀.right (a.right h)

end YMCS.Marked.Patch
end
