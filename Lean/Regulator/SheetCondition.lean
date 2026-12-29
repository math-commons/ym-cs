import SheetDiagonal
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}
variable {N b : ℝ} {A : Cover I J N} {a : I → ℝ} {H : I → I → ℝ}
    {m : ℕ}

theorem conditioned (t : Tame A b R P H) (deg : Degree A.proj m) (symm : Exchange A.proj R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a)
    (i : I) {y : J → E} (hy : y ∈ box J R) :
    |K μ R (lower m A.proj P) (traceTest A.proj h) (A.proj i) y -
      K μ R P h i (pull A.proj y)| ≤
      2*R*(∑ j ∈ (fiber A.proj i).erase i, a j) + 8*R*exp (-(b*N/2))*a i := by
  letI := prob μ r
  let x := pull A.proj y
  let G := sectionAt (lower m A.proj P) (A.proj i) y
  let U := sectionAt (traceTest A.proj h) (A.proj i) y
  let T := sectionAt h i x
  have hx : x ∈ box I R := pull_in hy _
  have cg : Continuous G := section_cont (lower_cont m _ t.cont) _ _
  have ct : Continuous T := section_cont d _ _
  refine (abs_sub_le _ (avg (law μ R) G T) _).trans (add_le_add ?_ ?_)
  · apply (single μ R).diff cg (section_cont (trace_cont _ d) _ _) ct
    intro z hz
    change |h (pull A.proj (update y (A.proj i) z)) - h (update x i z)| ≤ _
    rw [layer_one]
    exact expense p l (inside hx i hz) hz _
  · have e : 0 ≤ 2*R*a i := mul_nonneg (by positivity) (p i)
    have q : 0 ≤ 2*exp (-(b*N/2)) := by positivity
    refine ((single μ R).compare (u := h x) (v := lower m A.proj P y - P x)
      e q (section_cont t.cont i x) cg ct ?_ ?_).trans_eq (by ring)
    · intro z hz
      refine (l x hx i z hz).trans ?_
      rw [mul_comm _ (a _)]
      exact mul_le_mul_of_nonneg_left (diam hz (hx i)) (p i)
    · intro z hz
      exact diagonal t deg symm hb cap i hy hz

end Sheets
end YMCS.Gibbs
end
