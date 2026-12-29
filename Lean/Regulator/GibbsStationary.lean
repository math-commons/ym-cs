import GibbsBox
import GibbsReplace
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

def sectionAt (f : (I → E) → ℝ) (i : I) (x : I → E) (z : E) :=
  f (update x i z)

omit [Fintype I] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [InnerProductSpace ℝ E] in
lemma section_cont (c : Continuous h) (i : I) (x : I → E) :
    Continuous (sectionAt h i x) :=
  c.comp (continuous_const.update i continuous_id)

def K (μ : Measure E) (R : ℝ) (P h : (I → E) → ℝ) (i : I) (x : I → E) :=
  avg (law μ R) (sectionAt P i x) (sectionAt h i x)

lemma K_cont (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (c : Continuous P) (d : Continuous h) (i : I) : Continuous (K μ R P h i) := by
  letI := FiniteDimensional.proper ℝ E
  letI := prob μ r
  have w := single μ R
  unfold K avg part
  apply Continuous.div
  · apply w.cont
    exact (d.comp (continuous_update i)).mul (c.comp (continuous_update i)).rexp
  · apply w.cont
    exact (c.comp (continuous_update i)).rexp
  · exact fun x => (w.pos (section_cont c i x)).ne'

omit [Fintype I] [BorelSpace E] [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
lemma K_update (μ : Measure E) (R : ℝ) (P h : (I → E) → ℝ) (i : I)
    (x : I → E) (z : E) : K μ R P h i (update x i z) = K μ R P h i x := by
  have a (f : (I → E) → ℝ) : sectionAt f i (update x i z) = sectionAt f i x := by
    funext
    simp [sectionAt]
  rw [K,K,a,a]

lemma split_cube (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (d : Continuous h) (i : I) :
    (∫ x, h x ∂product μ R) =
      ∫ x, ∫ z, h (update x i z) ∂law μ R ∂product μ R := by
  letI := prob μ r
  letI := prob_cube I μ r
  exact resample (fun _ => law μ R) (law μ R) i (fun _ => law μ R) rfl
    (fun _ _ => rfl) ((cube μ r).int d)

/-- Exact stationarity of the tilted, truncated product. -/
theorem stationary (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (c : Continuous P) (d : Continuous h) (i : I) :
    avg (product μ R) P (K μ R P h i) = avg (product μ R) P h := by
  letI := prob μ r
  rw [avg,avg,split_cube μ r (h := fun x => K μ R P h i x * exp (P x))
    ((K_cont μ r c d i).mul c.rexp) i,split_cube μ r (h := fun x => h x * exp (P x))
    (d.mul c.rexp) i]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  simp_rw [K_update]
  rw [integral_const_mul]
  exact div_mul_cancel₀ _ ((single μ R).pos (section_cont c i x)).ne'

end YMCS.Gibbs
end
