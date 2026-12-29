import GibbsUniformMove
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [DecidableEq I]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
open Conditioning
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}



/-- Changing the common cutoff for expectations costs the sum of
coordinate seminorms, with no factor counting the other sites. -/
theorem move_test (t : Controlled (plain I) 0 R P H)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {s : ℝ} (q : 1 ≤ s) (u : s ≤ R) (o : I)
    (d : Continuous h) (y : ∀ i, 0 ≤ a i) (l : Lip R h a) :
    movement μ s R P h ≤ 2048/s*∑ i, a i := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
  have e : R ≤ 2^n*s := hn.le.trans (le_mul_of_one_le_right (by positivity) q)
  have v := sum_nonneg (s := univ) (fun i _ => y i)
  clear hn
  induction n generalizing s with
  | zero =>
    rw [pow_zero,one_mul] at e
    have p := zero_lt_one.trans_le q
    rw [movement,← le_antisymm u e,sub_self,abs_zero]
    positivity
  | succ n ih =>
    have p := zero_lt_one.trans_le q
    rcases le_total R (2*s) with w|w
    · have g := (t R (q.trans u) le_rfl).adjacent μ dim p (by linarith only [w]) u o d y l
      exact g.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by norm_num) p u) v)
    have j : 1 ≤ 2*s := by linarith only [q]
    have k := ih j w (by rwa [pow_succ,mul_assoc] at e)
    have g := (t (2*s) j w).adjacent μ dim p (by linarith) (by linarith) o d y (l.shrink w)
    exact (abs_sub_le _ _ _).trans ((add_le_add g k).trans_eq (by ring))

end YMCS.Gibbs
end
