import AxisResponse
/-!
# Uniform one-sign contribution from a rectangle of transverse modes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial

variable {x y p q s t r d z : ℝ} {N n i j m : ℕ}


def mode (p q : ℝ) (N n : ℕ) :=
  lap p * (1-lap q/4) * (1+(lap p+lap q)/4) * green (lap p + lap q) N n

lemma mode_nn (p q : ℝ) (b : 0 < N) (n : ℕ) : 0 ≤ mode p q N n := by
  have u := lap_nn p
  have v := lap_nn q
  have a : 0 ≤ 1-lap q/4 := by linarith only [lap_le q]
  rcases (add_nonneg u v).eq_or_lt with h | h
  · have hx : lap p = 0 := by linarith
    simp [mode,hx]
  have y := green_pos h b n
  unfold mode
  positivity

lemma Band.den (a : Band x p q) (b : 0 < N) :
    denominator (lap p + lap q) N ≤ 96*x := by
  have u : lap p + lap q ≤ 8 := by linarith only [lap_le p,lap_le q]
  refine (den_le a.mass b).trans ((discr_upper a.mass.le u).trans ?_)
  linarith only [a.frequency]

lemma Band.line (a : Band x p q) (b : 0 < N) (h : (n:ℝ)*x ≤ 1/8) :
    exp (-12)/(96*x) ≤ green (lap p + lap q) N n := by
  unfold green
  have u := small_pos a.mass
  exact (div_le_div_of_nonneg_left (exp_pos _).le (den_pos a.mass b) (a.den b)).trans
    (div_le_div_of_nonneg_right ((power_lower a h).trans (le_add_of_nonneg_right
      (pow_nonneg u.le _))) (den_pos a.mass b).le)

lemma Band.contribution (a : Band x p q) (b : 0 < N) (h : (n:ℝ)*x ≤ 1/8) :
    x * exp (-12)/12 ≤ mode p q N n := by
  have z := a.pos
  have t := mul_le_mul a.high a.filter (by norm_num) (lap_nn p)
  have m : 1 ≤ 1+(lap p + lap q)/4 := le_add_of_nonneg_right (by have := a.mass; positivity)
  have y := mul_le_mul t m (by norm_num) ((by positivity : 0 ≤ 16*x^2*(1/2)).trans t)
  have w := mul_le_mul y (a.line b h) (by positivity)
    ((by positivity : 0 ≤ 16*x^2*(1/2)*1).trans y)
  unfold mode
  refine le_trans ?_ w
  apply le_of_eq
  field_simp
  ring

#print axioms mode_nn
#print axioms Band.den
#print axioms Band.line
#print axioms Band.contribution

end YMCS.Marked.FiniteLevel.MixedUV.Axial
