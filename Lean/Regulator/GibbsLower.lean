import GibbsTight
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


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Tame.folded (t : Tame A b R P H) (hb : 0 ≤ b)
    (s : Pairing A.proj) (symm : s.Symmetric R P) (k : Tight R P) :
    Tame (plain J) 0 R (lower A.proj P) (foldedH A.proj H) := by
  have e (i j : I) := (single_le_sum (f := H i) (fun j _ => t.pos i j)
    (mem_univ j)).trans (t.row_plain hb i)
  refine ⟨lower_cont _ t.cont,?_,?_,s.lower_mixed t.mixed,s.bent symm k t.mixed e,s.slope t.slope⟩
  · intro i j
    exact div_nonneg (bundle_nonneg _ (fun v => bundle_nonneg _ (t.pos v) j) i) (by norm_num)
  · simpa using s.row (t.row_plain hb)

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
lemma budget_floor (W : Cell I J N) (y : ∀ i, 0 ≤ a i) : ∑ i, a i ≤ cost W a :=
  sum_le_sum fun i _ => le_mul_of_one_le_left (y i) (W.floor i)

end YMCS.Gibbs
end
