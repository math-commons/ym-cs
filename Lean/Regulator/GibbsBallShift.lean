import GibbsBallMean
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


lemma bracket {l u A B x y r : ℝ}
    (p : 0 < A) (v : A ≤ B) (w : B ≤ exp r*A)
    (a : l ≤ x) (b : x ≤ u)
    (e : (x-l)*A ≤ (y-l)*B) (d : (u-x)*A ≤ (u-y)*B) :
    |x-y| ≤ (u-l)*r := by
  have h : B-A ≤ B*r := by
    have g : exp (-r)*B ≤ A := by
      rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
      exact w
    linarith only [g,mul_le_mul_of_nonneg_right (add_one_le_exp (-r)) (p.trans_le v).le]
  apply le_of_mul_le_mul_right _ (p.trans_le v)
  rw [show |x-y| * B = |(x-y)*B| by rw [abs_mul,abs_of_pos (p.trans_le v)],abs_le]
  have k := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr (a.trans b))
  constructor
  · linarith only [k,d,mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr v)]
  · linarith only [k,e,mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr v)]

theorem ball_shift (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    {f g : E → ℝ} (c : Continuous f) (b : Slow R f) {s : ℝ} (r : 0 < R)
    (l : R/2 ≤ s) (u : s ≤ R) (d : Continuous g) {a z : ℝ}
    (h : ∀ x ∈ closedBall (0:E) R, |g x-z| ≤ a*(2*R)) :
    |avg (law μ s) f g - avg (law μ R) f g| ≤ 512/R*a := by
  have p : 0 < s := by linarith
  letI := prob μ p
  letI := prob μ r
  let x := z-a*(2*R)
  let y := z+a*(2*R)
  have g₀ : ∀ t ∈ closedBall (0:E) R, x ≤ g t := by
    intro t ht; unfold x; linarith only [(abs_le.mp (h t ht)).1]
  have g₁ : ∀ t ∈ closedBall (0:E) R, g t ≤ y := by
    intro t ht; unfold y; linarith only [(abs_le.mp (h t ht)).2]
  have q := keep μ p u c (show Continuous (fun w => g w-x) by fun_prop)
    (fun t ht => sub_nonneg.mpr (g₀ t ht))
  have w := keep μ p u c (show Continuous (fun w => y-g w) by fun_prop)
    (fun t ht => sub_nonneg.mpr (g₁ t ht))
  rw [(single μ s).sub c d continuous_const,(single μ R).sub c d continuous_const,
    (single μ s).const c,(single μ R).const c] at q
  rw [(single μ s).sub c continuous_const d,(single μ R).sub c continuous_const d,
    (single μ s).const c,(single μ R).const c] at w
  have e := (single μ s).mono c (continuous_const (y := x)) d
    (fun t ht => g₀ _ (closedBall_subset_closedBall u ht))
  have v := (single μ s).mono c d (continuous_const (y := y))
    (fun t ht => g₁ _ (closedBall_subset_closedBall u ht))
  rw [(single μ s).const c] at e v
  refine (bracket (ball_pos μ p c) (ball_mono μ c u) (shell μ dim c b r l u) e v q w).trans_eq ?_
  unfold y x
  field_simp
  ring

end YMCS.Gibbs
end
