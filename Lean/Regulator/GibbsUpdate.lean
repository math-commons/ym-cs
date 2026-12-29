import GibbsInfluence
import GibbsDifference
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

def shift (H : I → I → ℝ) (a : I → ℝ) (i j : I) :=
  (if j = i then 0 else a j) + 6*(64*H i j)*a i

omit [Fintype I] in
lemma shift_nn (y : ∀ i j, 0 ≤ H i j) (p : ∀ i, 0 ≤ a i) (i j : I) :
    0 ≤ shift H a i j := by
  unfold shift
  exact add_nonneg (by split; exact le_rfl; apply p) (mul_nonneg
    (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (y i j))) (p i))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma Tame.charge (t : Tame A b R P H) (o : I) (hb : 0 ≤ b)
    (p : ∀ i, 0 ≤ a i) (i : I) :
    cost (A.cell o hb) (shift H a i) ≤ cost (A.cell o hb) a -
      (A.cell o hb).weight i*a i/2 := by
  let W := A.cell o hb
  have y : ∀ i j, 0 ≤ 64*H i j := fun k j => mul_nonneg (by norm_num) (t.pos k j)
  have row (k) : ∑ j, exp (b*A.d k j)*(64*H k j) ≤ 1/12 := by
    simp_rw [mul_left_comm _ (64:ℝ),← mul_sum]
    linarith only [t.row k]
  have s := mul_le_mul_of_nonneg_right (A.price o hb _ y row i) (p i)
  have id : cost W (shift H a i) + W.weight i*a i =
      cost W a + (∑ j, W.weight j*(6*(64*H i j)))*a i := by
    have b : W.weight i*a i = ∑ j, if j = i then W.weight j*a j else 0 := by simp
    unfold cost
    rw [b,sum_mul,← sum_add_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold shift
    split <;> ring
  change cost W (shift H a i) ≤ cost W a - W.weight i*a i/2
  change (∑ j, W.weight j*(6*(64*H i j)))*a i ≤ W.weight i / 2 * a i at s
  linarith only [s,id]

theorem Tame.update_lip (t : Tame A b R P H)
    (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (r : 0 < R) (d : Continuous h) (p : ∀ i, 0 ≤ a i) (l : Lip R h a)
    (i : I) : Lip R (K μ R P h i) (shift H a i) := by
  intro x hx j w hw
  by_cases u : j = i
  · subst j
    rw [K_update,sub_self,abs_zero]
    exact mul_nonneg (shift_nn t.pos p _ _) dist_nonneg
  let y := update x j w
  have hy := inside hx j hw
  have l₁ : |avg (law μ R) (sectionAt P i y) (sectionAt h i y) -
      avg (law μ R) (sectionAt P i y) (sectionAt h i x)| ≤ a j * dist w (x j) := by
    letI := prob μ r
    apply (single μ R).diff (section_cont t.cont i y) (section_cont d i y) (section_cont d i x)
    intro z hz
    unfold sectionAt y
    rw [update_comm (β := fun _ => E) u w z x]
    have g := l _ (inside hx i hz) j w hw
    rwa [update_of_ne u] at g
  have l₂ := influence μ dim r (section_cont t.cont i x) (section_cont t.cont i y)
    (section_cont d i x) (t.bend x hx i) (t.bend y hy i) (p i)
    (mul_nonneg (t.pos i j) (dist_nonneg (x := w) (y := x j)))
    (fun _ a _ b => l.two hx i a b)
    (fun _ a _ b => t.mixed.two hx (Ne.symm u) hw a b)
  refine (abs_sub_le _ _ _).trans ((add_le_add l₁ l₂).trans ?_)
  rw [shift,if_neg u]
  linarith only [mul_nonneg (mul_nonneg (p i) (t.pos i j))
    (dist_nonneg (x := w) (y := x j))]

end YMCS.Gibbs
end
