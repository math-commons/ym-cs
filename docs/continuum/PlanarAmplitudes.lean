import ScreenedBound
/-!
# Uniform bounds before the transverse integration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

variable {x y s : ℝ}
lemma filt_range (h : 0 ≤ x) (v : x ≤ 4) : 0 ≤ filt x ∧ filt x ≤ 1 := by
  unfold filt
  constructor <;> linarith

lemma avg_range (a : 0 ≤ x) (b : 0 ≤ y) (c : x ≤ 4) (d : y ≤ 4) :
    0 ≤ avg x y ∧ avg x y ≤ x+y := by
  have u := filt_range a c
  have v := filt_range b d
  unfold avg
  constructor
  · exact div_nonneg (add_nonneg (mul_nonneg a v.1) (mul_nonneg b u.1)) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left v.2 a,mul_le_mul_of_nonneg_left u.2 b]

lemma gradient_decay (h : 0 ≤ s) (v : s ≤ 8) (a : 2 ≤ n) (b : 4*n ≤ N)
    (l : 0 < s → 4 ≤ N * √s) :
    |Odd.gradient s N n| ≤ 3*exp (-(n*√s)/4) := by
  rcases h.eq_or_lt with u|u
  · subst s
    have z := Odd.lower (by norm_num : (0:ℝ) ≤ 0) a b
    norm_num [small,discriminant] at z
    rw [abs_of_nonneg (by linarith : 0 ≤ Odd.gradient 0 N n)]
    simpa using zero_gradient a b
  have p := small_pos u
  have pos := lt_of_lt_of_le (by positivity : 0 < small s ^ n/4) (Odd.lower u.le a b)
  have r := root_denom u v (l u)
  have g : (small s^n-small s^(N-n))/(1-small s^N) ≤ 2*small s^n := by
    rw [div_le_iff₀ (by linarith : 0 < 1-small s^N)]
    nlinarith [mul_le_mul_of_nonneg_left r (pow_pos p n).le,pow_pos p (N-n)]
  rw [abs_of_pos pos,Odd.gradient_formula u a (by omega),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_left g (by positivity)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right v (pow_pos p n).le,root_power u v n]

lemma even_decay (a : 0 ≤ x) (b : 0 ≤ y) (c : x ≤ 4) (d : y ≤ 4)
    (u : 2 ≤ n) (v : 4*n ≤ N) (l : 0 < x+y → 4 ≤ N * √(x+y)) :
    |evenLine N n x y| ≤ 12*(n*√(x+y))*exp (-(n*√(x+y))/4) := by
  have z := avg_range a b c d
  rcases (add_nonneg a b).eq_or_lt with e|e
  · have r : avg x y = 0 := by linarith [z.1,z.2]
    rw [evenLine,r,← e]
    simp
  have m : x+y ≤ 8 := by linarith
  have nn : 0 < N := by omega
  have p := small_pos e
  have q := root_denom e m (l e)
  have h := green_pos e nn n
  have j := discr_pos e
  have k := sqrt_pos.mpr e
  have r : small (x+y)^(N-n) ≤ small (x+y)^n :=
    pow_le_pow_of_le_one p.le (small_lt e).le (by omega)
  have w : (x+y)*green (x+y) N n ≤ 2*√(x+y)*small (x+y)^n := by
    rw [green,← mul_div_assoc,div_le_iff₀ (den_pos e nn),denominator]
    have t : √(x+y) ≤ discriminant (x+y) * (1-small (x+y)^N) :=
      le_trans (by norm_num; linarith)
        (mul_le_mul (disc_low e.le) q (by norm_num) j.le)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by positivity))
    rw [show 2*√(x+y)*small (x+y)^n*√(x+y) = 2*(x+y)*small (x+y)^n by
      linear_combination 2*small (x+y)^n * Real.sq_sqrt e.le]
    nlinarith [mul_le_mul_of_nonneg_left r e.le]
  have z0 := z.1
  rw [evenLine,abs_of_nonneg (by positivity)]
  refine le_trans (b:= (n:ℝ)*(x+y)*3*green (x+y) N n) ?_ ?_
  · gcongr
    · exact z.2
    linarith
  rw [show (n:ℝ)*(x+y)*3*green (x+y) N n = 3*n*((x+y)*green (x+y) N n) by ring]
  refine (mul_le_mul_of_nonneg_left w (by positivity)).trans ?_
  have g := mul_le_mul_of_nonneg_left (root_power e m n) (show 0 ≤ 12*n*√(x+y) by positivity)
  linarith [show 0 ≤ n*√(x+y)*small (x+y)^n by positivity]

#print axioms even_decay
#print axioms gradient_decay

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
