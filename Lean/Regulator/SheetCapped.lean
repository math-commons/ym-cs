import SheetPressure
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}
    {m : ℕ}

omit [DecidableEq I] [DecidableEq J] in
lemma test_deriv (p : 0 < m) (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (proj : I → J) (c : Continuous P) (u : ℝ) :
    HasDerivAt (fun t => (m:ℝ)*free μ R (fun y => t*lower m proj P y) -
      free μ R (fun x => t*P x))
      (repeatMean m μ R proj (fun x => u*P x) P -
        avg (product μ R) (fun x => u*P x) P) u := by
  letI := prob_cube I μ r
  letI := prob_cube J μ r
  have h := (((cube μ r).log_part (lower_cont m proj c) u).const_mul (m:ℝ)).sub
    ((cube μ r).log_part c u)
  have eq : lower m proj (fun x => u*P x) = fun y => u*lower m proj P y := by
    funext; unfold lower; ring
  have f : traceTest proj P = fun y => (m:ℝ)*lower m proj P y := by
    have g : (m:ℝ) ≠ 0 := by positivity
    funext; unfold lower traceTest; field_simp
  rw [repeatMean,eq,f,avg_mul]
  exact h

/-- Comparison before the radius shells. Both integrals use the same
one-site law and independent sites on their respective tori. -/
theorem capped (t : Tame A b R P H) (zero : ∀ i, A.d i i = 0)
    (deg : Degree A.proj m) (symm : Exchange A.proj R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 0 < R) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2)) :
    |(m:ℝ)*free μ R (lower m A.proj P) - free μ R P| ≤
      Fintype.card I*(32*R^2*exp (-(b*N/2))) := by
  letI := prob_cube I μ r
  letI := prob_cube J μ r
  have d := test_deriv deg.1 μ r A.proj t.cont
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun u => (d u).continuousAt)).continuousOn
    (fun u _ => d u)
  have a := pressure t zero deg symm μ dim r hb cap hu
  unfold discrepancy at a
  rw [e] at a
  simpa [free,part] using a

end Sheets
end YMCS.Gibbs
end
