import AxisWindow
/-!
# A uniform axial Gaussian mixed-pair lower bound without a continuum Fourier limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial

variable {x y p q s t r d z : ℝ} {N n i j m : ℕ}


def magnitude (N n : ℕ) :=
  (n:ℝ)^3 * (1/(N:ℝ)^3 + (∑ ij ∈ box N, sample N n ij)/(N:ℝ)^2)

def minimum := exp (-12)/(12*8^3)
def threshold := 3*minimum^2
def gaussian (N n : ℕ) : ℂ := ((3 * magnitude N n ^ 2 : ℝ) : ℂ)

theorem positive : 0 < minimum := by unfold minimum; positivity
theorem threshold_pos : 0 < threshold := by unfold threshold; have := positive; positivity

lemma line_bound (e : N = 8*m*n) (a : 0 < m) (b : 0 < n) :
    minimum ≤ magnitude N n := by
  have h : 0 < N := by rw [e]; positivity
  have y := div_le_div_of_nonneg_right (lower_sum e a b) (by positivity : 0 ≤ (N:ℝ)^2)
  have k := y.trans (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 1/(N:ℝ)^3))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity : (0:ℝ) ≤ n^3))
  apply le_of_eq
  have v := congrArg (fun z : ℝ => z^3) (ratio e h)
  change ((n:ℝ)*((m:ℝ)/N))^3 = ((1:ℝ)/8)^3 at v
  calc
    minimum = ((1:ℝ)/8)^3 * exp (-12) / 12 := by unfold minimum; ring
    _ = _ := by rw [← v]; ring

theorem pair_bound (e : N = 8*m*n) (a : 0 < m) (b : 0 < n) :
    threshold ≤ ‖gaussian N n‖ := by
  rw [gaussian,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ positive.le (line_bound e a b) 2) (by norm_num)

#print axioms positive
#print axioms threshold_pos
#print axioms line_bound
#print axioms pair_bound

end YMCS.Marked.FiniteLevel.MixedUV.Axial
