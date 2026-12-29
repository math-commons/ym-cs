import CloverShellTangentSum
/-! An exponential incident weight minus one has a convergent multiplicative bound in the same test norm. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

lemma Price.scalar (μ : Measure (ι → E)) (A : Finset ι) (c : ℝ) (h : 0 ≤ c) :
    Price μ A (fun _ => (c:ℂ)) c := by
  have u : Local (∅ : Finset ι) c (fun _ : ι → E => (c:ℂ)) :=
    ⟨h,measurable_const,by simp [abs_of_nonneg h],fun _ _ _ => rfl⟩
  simpa using u.price μ A

lemma Price.power (h : Price μ A f p) (n : ℕ) : Price μ A (f^n) (p^n) := by
  induction n with
  | zero => simpa using Local.one.price μ A
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma Price.growth (h : Price μ A f p) :
    Price μ A (fun x => Complex.exp (f x) - 1) (Real.exp p - 1) := by
  have a (z : ℂ) := YMCS.OrderedExp.shifted z
  simp only [← Complex.exp_eq_exp_ℂ] at a
  have u := YMCS.OrderedExp.shifted p
  rw [← Real.exp_eq_exp_ℝ] at u
  simp_rw [← (a _).tsum_eq]
  apply Price.sum u
  intro n
  simp only [Complex.real_smul,smul_eq_mul]
  exact (Price.scalar μ A ((↑(n+1).factorial)⁻¹) (by positivity)).mul (h.power (n+1))

lemma Price.gain (h : Price μ A f p) (k : p ≤ 1/2) :
    Price μ A (fun x => Complex.exp (f x) - 1) (2*p) := by
  refine h.growth.mono ?_
  have a := Real.exp_bound_div_one_sub_of_interval h.nn (by linarith : p < 1)
  have b := (le_div_iff₀ (by linarith : 0 < 1-p)).mp a
  nlinarith only [b, h.nn, k,
    mul_nonneg (show 0 ≤ 1/2-p by linarith) h.nn,
    mul_nonneg (show 0 ≤ 1/2-p by linarith) (sub_nonneg.mpr (Real.one_le_exp h.nn))]

end YMCS.Marked.Patch
end
