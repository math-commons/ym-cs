import CloverShellTangentRate
/-! Transfer the estimates through almost-everywhere equality and a nonzero common scalar, including for complex reference densities. -/
set_option autoImplicit false
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section
namespace YMCS.Marked.Patch
variable {ι E : Type*} [LinearOrder ι] [MeasurableSpace E]
    {S T A B : Finset ι} {i : ι} {f g W H : (ι → E) → ℂ}
    {r s p q K L M : ℝ} {μ : Measure (ι → E)}

structure Close (μ : Measure (ι → E)) (W : (ι → E) → ℂ) (r : ℝ) : Prop where
  live : Z μ W ≠ 0
  int : Integrable W μ
  bound : ∀ {S : Finset ι} {p : ℝ} {f : (ι → E) → ℂ}, Local S p f →
    ‖readAt μ W f‖ ≤ 2^S.card * p
  test : ∀ {S : Finset ι} {p : ℝ} {f : (ι → E) → ℂ}, Local S p f →
    ‖readAt μ W f - ∫ x, f x ∂μ‖ ≤ 8*r*((2^S.card-1)*p)

omit [LinearOrder ι] in
lemma Close.scale (a : Close μ W r) {c : ℂ} (b : c ≠ 0)
    (h : H =ᵐ[μ] fun x => c * W x) : Close μ H r := by
  have e : Z μ H = c * Z μ W := (integral_congr_ae h).trans (integral_const_mul _ _)
  have k (f : (ι → E) → ℂ) : readAt μ H f = readAt μ W f := by
    have v : (fun x => H x * f x) =ᵐ[μ] fun x => c * (W x * f x) := by
      filter_upwards [h] with x y
      rw [y,mul_assoc]
    rw [readAt,integral_congr_ae v,integral_const_mul,e,mul_div_mul_left _ _ b,readAt]
  exact ⟨e.trans_ne (mul_ne_zero b a.live),(a.int.const_mul c).congr h.symm,
    fun t => by rw [k]; exact a.bound t,fun t => by rw [k]; exact a.test t⟩

omit [LinearOrder ι] in
lemma Close.mono (a : Close μ W r) (e : r ≤ s) : Close μ W s :=
  ⟨a.live,a.int,fun t => a.bound t,fun t => (a.test t).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (by norm_num))
      (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) t.nn))⟩

end YMCS.Marked.Patch
end
