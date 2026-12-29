import WindowLimit
/-! A weak spatial limit plus stability inside shrinking neighborhoods identifies sharp values. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked

variable {N : Shape} {β : ℝ} {l r n : ℕ} {R h : ℤ} {ι : Type}
    {K : ℤ → ι → ι → ℂ}

variable [Fintype ι]

lemma detects (G : ι → ℂ) (P : ℂ) (w : ι → ℝ) (p : ∀ v, 0 ≤ w v) (a : ∑ v, w v = 1)
    {ε : ℝ} (t : 2*ε ≤ ‖P‖) (b : ‖∑ v, (w v:ℂ)*G v‖ < ε) :
    ∃ v, w v ≠ 0 ∧ ε < ‖P-G v‖ := by
  by_contra! z
  have one : ∑ v, (w v:ℂ)*P = P := by
    rw [← sum_mul,← Complex.ofReal_sum,a,Complex.ofReal_one,one_mul]
  have sub : ‖P - ∑ v, (w v:ℂ)*G v‖ ≤ ε := by
    conv_lhs => arg 1; lhs; rw [← one]
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have k (v) : ‖(w v:ℂ)*P - (w v:ℂ)*G v‖ ≤ w v * ε := by
      by_cases e : w v = 0
      · simp [e]
      rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p v)]
      exact mul_le_mul_of_nonneg_left (z v e) (p v)
    exact (sum_le_sum (fun v _ => k v)).trans_eq (by rw [← sum_mul,a,one_mul])
  linarith only [norm_le_norm_sub_add P (∑ v, (w v:ℂ)*G v),t,b,sub]

theorem identify {A : ℕ → Type} [∀ i, Fintype (A i)]
    (P : ℕ → ℂ) (G : ∀ i, A i → ℂ) (w : ℕ → ∀ i, A i → ℝ)
    (good : ∀ k, ∀ᶠ i in atTop, (∀ v, 0 ≤ w k i v) ∧ ∑ v, w k i v = 1)
    (weak : ∀ k, Tendsto (fun i => ∑ v, (w k i v:ℂ)*G i v) atTop (𝓝 0))
    (stable : ∀ j : ℕ → ℕ, Tendsto j atTop atTop → ∀ v : (k : ℕ) → A (j k),
      (∀ k, w k (j k) (v k) ≠ 0) →
      Tendsto (fun k => P (j k)-G (j k) (v k)) atTop (𝓝 0)) :
    Tendsto P atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  by_contra h
  have bad : ∃ᶠ i in atTop, ε ≤ dist (P i) 0 := by simpa [Filter.Frequently] using h
  have r (k : ℕ) : ∃ i, k ≤ i ∧ ∃ v, w k i v ≠ 0 ∧ ε/2 < ‖P i - G i v‖ := by
    obtain ⟨i,z,f,⟨b,a⟩,c⟩ := (bad.and_eventually ((eventually_ge_atTop k).and
      ((good k).and (Metric.tendsto_nhds.mp (weak k) (ε/2) (half_pos e))))).exists
    rw [dist_zero_right] at z c
    exact ⟨i,f,detects _ _ _ b a (by linarith) c⟩
  choose j m y using r
  choose v p d using y
  have u : Tendsto j atTop atTop := tendsto_atTop_mono m tendsto_id
  obtain ⟨k,x⟩ := (Metric.tendsto_nhds.mp (stable j u v p) (ε/2) (half_pos e)).exists
  rw [dist_zero_right] at x
  exact (lt_asymm (d k) x)

#print axioms detects
#print axioms identify

end YMCS.Torus.WilsonLoop.Time.Separation

