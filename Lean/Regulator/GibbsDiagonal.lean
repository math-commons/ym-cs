import GibbsUpdate
import GibbsPair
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

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem Tame.remote (t : Tame A b R P H) (hb : 0 ≤ b)
    (cap : R^2 ≤ exp (b*N/2)) {i j : I} (sep : N ≤ A.d i j) :
    H i j*R^2 ≤ exp (-(b*N/2)) := by
  have q : exp (b*N)*H i j ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left sep hb)) (t.pos i j)).trans ?_
    exact (single_le_sum (f := fun k => exp (b*A.d i k)*H i k)
      (fun k _ => mul_nonneg (exp_pos _).le (t.pos i k)) (mem_univ j)).trans
        ((t.row i).trans (by norm_num))
  have f := mul_le_mul_of_nonneg_right q (exp_pos (-(b*N/2))).le
  rw [mul_right_comm,← exp_add,show b*N+-(b*N/2) = b*N/2 by ring,one_mul] at f
  exact (mul_le_mul_of_nonneg_left cap (t.pos i j)).trans
    ((mul_comm _ _).trans_le f)

variable [DecidableEq J]

theorem Tame.diagonal (t : Tame A b R P H) (s : Pairing A.proj) (symm : s.Symmetric R P)
    (μ : Measure E) [μ.IsAddHaarMeasure] (r : 0 < R)
    (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a)
    (i : I) {y : J → E} (hy : y ∈ box J R) :
    |K μ R (lower A.proj P) (traceTest A.proj h) (A.proj i) y -
      K μ R P h i (pull A.proj y)| ≤
      2*R*a (s.swap i) + 8*R*exp (-(b*N/2))*a i := by
  letI := prob μ r
  let x := pull A.proj y
  let G := sectionAt (lower A.proj P) (A.proj i) y
  let U := sectionAt (traceTest A.proj h) (A.proj i) y
  let T := sectionAt h i x
  have hx : x ∈ box I R := pull_in hy _
  have cg : Continuous G := section_cont (lower_cont _ t.cont) _ _
  have ct : Continuous T := section_cont d _ _
  refine (abs_sub_le _ (avg (law μ R) G T) _).trans (add_le_add ?_ ?_)
  · apply (single μ R).diff cg (section_cont (trace_cont _ d) _ _) ct
    intro z hz
    change |h (pull A.proj (update y (A.proj i) z)) - h (update x i z)| ≤ _
    rw [s.both]
    refine (l _ (inside hx i hz) _ z hz).trans ?_
    rw [mul_comm _ (a _)]
    exact mul_le_mul_of_nonneg_left (diam hz ((inside hx i hz) _)) (p _)
  · have e : 0 ≤ 2*R*a i := mul_nonneg (by positivity) (p i)
    have q : 0 ≤ 2*exp (-(b*N/2)) := by positivity
    refine ((single μ R).compare (u := h x) (v := lower A.proj P y - P x)
      e q (section_cont t.cont i x) cg ct ?_ ?_).trans_eq (by ring)
    · intro z hz
      refine (l x hx i z hz).trans ?_
      rw [mul_comm _ (a _)]
      exact mul_le_mul_of_nonneg_left (diam hz (hx i)) (p i)
    · intro z hz
      refine (s.diagonal symm t.mixed i hy hz).trans ?_
      have k := t.remote hb cap (A.sep _ _ (s.same i) (s.other i))
      have u := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (diam hz (hy (A.proj i))) 2) (t.pos (s.swap i) i)
      linarith only [k,u]

end YMCS.Gibbs
end
