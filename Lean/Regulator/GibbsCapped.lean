import GibbsPressure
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

def free (μ : Measure E) (R : ℝ) (P : (I → E) → ℝ) :=
  log (part (product μ R) P)

omit [DecidableEq I] [DecidableEq J] in
lemma test_deriv (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (proj : I → J) (c : Continuous P) (u : ℝ) :
    HasDerivAt (fun t => 2*free μ R (fun y => t*lower proj P y) -
      free μ R (fun x => t*P x))
      (repeatMean μ R proj (fun x => u*P x) P -
        avg (product μ R) (fun x => u*P x) P) u := by
  letI := prob_cube I μ r
  letI := prob_cube J μ r
  have h := (((cube μ r).log_part (lower_cont proj c) u).const_mul 2).sub
    ((cube μ r).log_part c u)
  have eq : lower proj (fun x => u*P x) = fun y => u*lower proj P y := by
    funext; unfold lower; ring
  have f : traceTest proj P = fun y => 2*lower proj P y := by
    funext; unfold lower traceTest; ring
  rw [repeatMean,eq,f,avg_mul]
  exact h

/-- Comparison before the radius shells. Both integrals use the same
one-site law and independent sites on their respective tori. -/
theorem Tame.capped (t : Tame A b R P H) (zero : ∀ i, A.d i i = 0)
    (s : Pairing A.proj) (symm : s.Symmetric R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 0 < R) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2)) :
    |2*free μ R (lower A.proj P) - free μ R P| ≤
      Fintype.card I*(32*R^2*exp (-(b*N/2))) := by
  letI := prob_cube I μ r
  letI := prob_cube J μ r
  have d := test_deriv μ r A.proj t.cont
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one
    (continuous_iff_continuousAt.mpr (fun u => (d u).continuousAt)).continuousOn
    (fun u _ => d u)
  have a := t.pressure zero s symm μ dim r hb cap hu
  unfold discrepancy at a
  rw [e] at a
  simpa [free,part] using a

end YMCS.Gibbs
end
