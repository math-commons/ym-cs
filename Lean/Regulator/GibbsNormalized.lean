import GibbsFraction
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}


variable {X : Type} [MeasurableSpace X] {ν : Measure X} {f g v : X → ℝ}

/-- Normalization removes every constant part of a log difference. -/
theorem small_ratio (a : Integrable f ν) (c : Integrable g ν)
    (p : 0 < ∫ x, f x ∂ν) (q : 0 < ∫ x, g x ∂ν) (d : Measurable v)
    {z e : ℝ} (r : ∀ᵐ x ∂ν, 0 < f x ∧ 0 < g x ∧ 0 ≤ v x ∧ v x ≤ 1 ∧
        |log (f x)-log (g x)-z| ≤ e) :
    |(∫ x, v x*f x ∂ν)/(∫ x, f x ∂ν) - (∫ x, v x*g x ∂ν)/(∫ x, g x ∂ν)| ≤ 2*e := by
  have unit : ∀ᵐ x ∂ν, 0 ≤ v x ∧ v x ≤ 1 := r.mono fun _ h => ⟨h.2.2.1,h.2.2.2.1⟩
  have test {F : X → ℝ} (i : Integrable F ν) (b : ∀ᵐ x ∂ν, 0 < F x) :
      Integrable (fun x => v x*F x) ν ∧ 0 ≤ (∫ x, v x*F x ∂ν) ∧
        (∫ x, v x*F x ∂ν) ≤ (∫ x, F x ∂ν) := by
    have j : ∀ᵐ x ∂ν, 0 ≤ v x*F x ∧ v x*F x ≤ F x := by
      filter_upwards [unit,b] with x p h
      exact ⟨mul_nonneg p.1 h.le,mul_le_of_le_one_left h.le p.2⟩
    have k : Integrable (fun x => v x*F x) ν :=
      i.mono' (d.aestronglyMeasurable.mul i.aestronglyMeasurable)
        (j.mono fun x h => (Real.norm_of_nonneg h.1).trans_le h.2)
    exact ⟨k,integral_nonneg_of_ae (j.mono fun _ h => h.1),
      integral_mono_ae k i (j.mono fun _ h => h.2)⟩
  obtain ⟨m,x₀,x₁⟩ := test a (r.mono fun _ h => h.1)
  obtain ⟨n,y₀,y₁⟩ := test c (r.mono fun _ h => h.2.1)
  have j : ∀ᵐ x ∂ν, exp (z-e)*g x ≤ f x ∧ exp (-z-e)*f x ≤ g x := by
    filter_upwards [r] with x h
    obtain ⟨p,q,_,_,t⟩ := h
    rw [← Real.log_le_log_iff (mul_pos (exp_pos _) q) p,
      ← Real.log_le_log_iff (mul_pos (exp_pos _) p) q,
      Real.log_mul (exp_pos _).ne' q.ne',Real.log_mul (exp_pos _).ne' p.ne',
      Real.log_exp,Real.log_exp]
    rw [abs_le] at t
    constructor <;> linarith
  refine normalize_pair (z := z) p q x₀ y₀ x₁ y₁ ?_ ?_ ?_ ?_ <;> rw [← integral_const_mul]
  · exact integral_mono_ae (c.const_mul _) a (j.mono fun _ h => h.1)
  · exact integral_mono_ae (a.const_mul _) c (j.mono fun _ h => h.2)
  · apply integral_mono_ae (n.const_mul _) m
    filter_upwards [j,unit] with x h b
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.1 b.1
  apply integral_mono_ae (m.const_mul _) n
  filter_upwards [j,unit] with x h b
  rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h.2 b.1

end YMCS.Gibbs
end
