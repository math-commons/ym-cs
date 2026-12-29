import ShellGate
/-!
# Transverse lattice symbols on a fixed rectangle of modes
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial

variable {x y p q s t r d z : ℝ} {N n i j m : ℕ}


def lap (p : ℝ) := 4 * sin (π*p)^2

lemma lap_nn (p : ℝ) : 0 ≤ lap p := by unfold lap; positivity

lemma lap_le (p : ℝ) : lap p ≤ 4 := by
  unfold lap
  nlinarith [sin_le_one (π*p),neg_one_le_sin (π*p)]

lemma quadratic (p : ℝ) : lap p ≤ 64*p^2 := by
  have a : π^2 ≤ 16 := by nlinarith [pi_pos, pi_lt_four]
  unfold lap
  nlinarith only [(@sin_sq_le_sq (π*p)),mul_le_mul_of_nonneg_right a (sq_nonneg p)]

lemma lap_ge (a : 0 ≤ p) (b : p ≤ 1/2) : 16*p^2 ≤ lap p := by
  have h := mul_le_sin (mul_nonneg pi_pos.le a)
    (show π*p ≤ π/2 by linarith only [mul_le_mul_of_nonneg_left b pi_pos.le])
  rw [show 2/π*(π*p) = 2*p by field_simp] at h
  unfold lap
  nlinarith [pow_le_pow_left₀ (by positivity) h 2]

structure Band (x p q : ℝ) : Prop where
  pos : 0 < x
  small : x ≤ 1/8
  lower : x ≤ p
  upper : p ≤ 2*x
  other : 0 ≤ q
  top : q ≤ x

lemma Band.high (a : Band x p q) : 16*x^2 ≤ lap p := by
  have h := a.pos
  refine le_trans ?_ (lap_ge (h.le.trans a.lower) (by linarith [a.upper,a.small]))
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.le a.lower 2) (by norm_num)

lemma Band.filter (a : Band x p q) : 1/2 ≤ 1-lap q/4 := by
  have b := pow_le_pow_left₀ a.other (a.top.trans a.small) 2
  linarith only [b,quadratic q]

lemma Band.frequency (a : Band x p q) : √(lap p + lap q) ≤ 24*x := by
  have h := a.pos
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  nlinarith only [pow_le_pow_left₀ (h.le.trans a.lower) a.upper 2,
    pow_le_pow_left₀ a.other a.top 2, quadratic p,quadratic q,sq_nonneg x]

lemma Band.mass (a : Band x p q) : 0 < lap p + lap q := by
  have := a.pos
  exact add_pos_of_pos_of_nonneg ((by positivity : 0 < 16*x^2).trans_le a.high) (lap_nn _)

#print axioms lap_nn
#print axioms lap_le
#print axioms quadratic
#print axioms lap_ge
#print axioms Band.high
#print axioms Band.filter
#print axioms Band.frequency
#print axioms Band.mass

end YMCS.Marked.FiniteLevel.MixedUV.Axial
