import SmallLower
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real

lemma saving : exp (-12) ≤ 1/16 := by
  have u : (4:ℝ) ≤ exp 3 := by linarith only [add_one_le_exp 3]
  have g := pow_le_pow_left₀ (by norm_num) u 2
  rw [← exp_nat_mul,Nat.cast_ofNat] at g
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [g,exp_le_exp.mpr (by norm_num : (2:ℝ)*3 ≤ 12)])

theorem compare {u : ℝ} (p : 0 < u) (g : SU) :
    factor (u^2) g ≤ ball ((4/u)^2) g + (1/16)*factor ((u/2)^2) g := by
  have v := ((weight_factor (sq_nonneg u)).range g).2
  have b := ((weight_factor (sq_nonneg (u/2))).range g).1
  unfold ball
  split
  · exact v.trans (le_add_of_nonneg_right (by positivity))
  next h =>
    rw [zero_add,factor,factor]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right saving (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    have t := lt_of_not_ge h
    rw [div_pow,div_lt_iff₀ (sq_pos_of_pos p)] at t
    linarith only [t]

theorem normal_step {u : ℝ} (p : 0 < u) :
    normal (u^2) ≤ smallMass ((4/u)^2) + (1/16)*normal ((u/2)^2) := by
  have a (t : ℝ) := unit_int (μ := haar) ((weight_factor (sq_nonneg t)).measurable)
    (weight_factor (sq_nonneg t)).range
  have k := weight_ball ((4/u)^2)
  have b := unit_int (μ := haar) k.measurable k.range
  rw [normal,normal,← ball_test,← integral_const_mul,← integral_add b ((a (u/2)).const_mul _)]
  exact integral_mono (a u) (b.add ((a (u/2)).const_mul _)) (compare p)

lemma normal_small {s : ℝ} (p : 0 ≤ s) : normal s ≤ 1 := by
  have a := weight_factor p
  refine (integral_mono (unit_int a.measurable a.range) (integrable_const (1:ℝ))
    (fun g => (a.range g).2) (μ := haar)).trans_eq ?_
  simp

theorem normal_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ, 0 < u → normal (u^2) ≤ C / u^3 := by
  obtain ⟨c,q,k⟩ := small_upper
  let C := max 1 (128*c)
  have a : 1 ≤ C := le_max_left _ _
  have b : 128*c ≤ C := le_max_right _ _
  have h (n : ℕ) : ∀ u : ℝ, 0 < u → u ≤ 2^n → normal (u^2) ≤ C / u^3 := by
    induction n with
    | zero =>
      intro u p e
      rw [pow_zero] at e
      refine (normal_small (sq_nonneg _)).trans ((le_div_iff₀ (by positivity)).mpr ?_)
      rw [one_mul]
      exact (pow_le_one₀ p.le e).trans a
    | succ n ih =>
      intro u p e
      rw [pow_succ] at e
      have d := ih (u/2) (by positivity) (by linarith only [e])
      refine (normal_step p).trans ((add_le_add (k (4/u) (by positivity))
        (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 1/16))).trans ?_)
      field_simp
      linarith only [b]
  refine ⟨C,zero_lt_one.trans_le a,fun u p => ?_⟩
  obtain ⟨n,d⟩ := pow_unbounded_of_one_lt u (by norm_num : (1:ℝ)<2)
  exact h n u p d.le

end
end YMCS.Torus.Vacuum.Forest
