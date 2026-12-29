import GibbsSeries
import GibbsComparison
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Vertices Conditioning Function
variable {I J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input I α E ℂ) (P : Parameters) (v : α → ℂ)
    {N b R : ℝ} {A : Cover I J N}

variable [Fintype I] [LinearOrder I]

variable [InnerProductSpace ℝ E] {V P v}

omit [InnerProductSpace ℝ E] in
lemma Local.diag (t : Local V P v A b) (hb : 0 ≤ b) (i : I) :
    matrix V P v i i ≤ 1/1024 := by
  exact (le_mul_of_one_le_left (matrix_nn V P v i i)
    (one_le_exp (mul_nonneg hb (A.pos i i)))).trans
      ((single_le_sum (f := fun j => exp (b*A.d i j)*matrix V P v i j)
        (fun j _ => mul_nonneg (exp_pos _).le (matrix_nn V P v i j))
        (mem_univ i)).trans (t.weighted i))

lemma real_bound {f g : α → ℝ} {u w : ℝ} (a : HasSum f u) (d : HasSum g w)
    (h : ∀ i, |f i| ≤ g i) : |u| ≤ w := by
  rw [← Real.norm_eq_abs]
  exact a.norm_le_of_bounded d (by simpa only [Real.norm_eq_abs])

theorem Local.controlled (t : Local V P v A b) (hb : 0 ≤ b) (c : Coordinates V) :
    Controlled A b (P.δ/P.t) (exponent V P v) (matrix V P v) := by
  intro R r q
  have y := zero_lt_one.trans_le r
  have f {x : I → E} (hx : x ∈ box I R) := t.hasSum (grow hx q)
  have m (i j) : HasSum (link V P v i j) (matrix V P v i j) := (t.summable i j).hasSum
  refine ⟨t.continuous c,matrix_nn V P v,t.weighted,?_,?_,?_⟩
  · intro x hx i j n z hz w hw
    have d := (f (inside (inside hx j hw) i hz)).sub (f (inside hx i hz))
    exact real_bound (d.sub ((f (inside hx j hw)).sub (f hx)))
      (((m i j).mul_right (dist z (x i))).mul_right (dist w (x j)))
      (fun a => c.second P v a r q hx n hz hw)
  · intro x hx i z hz w hw
    have d := (f (inside hx i hz)).add (f (inside hx i hw))
    have g := (f (inside hx i (mid_mem hz hw))).mul_left 2
    refine (le_abs_self _).trans ((real_bound (d.sub g) ((m i i).mul_right (dist z w^2))
      (fun a => c.bend P v a r q hx i hz hw)).trans ?_)
    exact (mul_le_mul_of_nonneg_right ((t.diag hb i).trans
      (by norm_num : (1:ℝ)/1024 ≤ 1/8)) (sq_nonneg _)).trans_eq (by ring)
  · intro x hx i z hz
    refine (real_bound ((f (inside hx i hz)).sub (f hx))
      (((m i i).mul_right R).mul_right (dist z (x i)))
      (fun a => c.first P v a r q hx i hz)).trans ?_
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ((t.diag hb i).trans (by norm_num : (1:ℝ)/1024 ≤ 1/32))
        y.le).trans_eq (by ring)) dist_nonneg

end YMCS.Gibbs
end
