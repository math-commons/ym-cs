import AxisSymbol
/-!
# The positive decaying root for the one-dimensional massive lattice Green function
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial

variable {x y p q s t r d z : ℝ} {N n i j m : ℕ}


def discriminant (s : ℝ) := √(s^2 + 4*s)
def small (s : ℝ) := 1+s/2 - discriminant s/2
def large (s : ℝ) := 1+s/2 + discriminant s/2

lemma discr_pos (a : 0 < s) : 0 < discriminant s := by unfold discriminant; positivity
lemma discr_upper (a : 0 ≤ s) (b : s ≤ 8) : discriminant s ≤ 4*√s := by
  apply sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [sq_sqrt a]⟩

lemma factor (a : 0 ≤ s) : small s * large s = 1 := by
  have h : discriminant s ^ 2 = s^2 + 4*s := sq_sqrt (by positivity)
  unfold small large
  linarith only [h]

lemma large_gt (a : 0 < s) : 1 < large s := by
  unfold large
  linarith [discr_pos a]

lemma small_pos (a : 0 < s) : 0 < small s := by
  have h := zero_lt_one.trans (large_gt a)
  apply pos_of_mul_pos_left _ h.le
  rw [factor a.le]
  exact one_pos

lemma small_lt (a : 0 < s) : small s < 1 := by
  have h := large_gt a
  apply lt_of_mul_lt_mul_right _ (zero_lt_one.trans h).le
  simpa only [factor a.le,one_mul] using (show small s * large s < 1 * large s by
    rwa [factor a.le,one_mul])

lemma root_eq (a : 0 ≤ s) : (2+s)*small s = 1 + small s^2 := by
  have h : 2+s = small s+large s := by unfold small large; ring
  rw [h]
  linarith only [factor a]

lemma root_lower (a : 0 < s) (b : s ≤ 8) : exp (-(4*√s)) ≤ small s := by
  have e : √s ≤ 3 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have f : s ≤ 3*√s := by nlinarith only [sq_sqrt a.le,
    mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg s)]
  have h : large s ≤ exp (4*√s) := by
    unfold large
    linarith only [add_one_le_exp (4*√s),f,discr_upper a.le b,Real.sqrt_nonneg s]
  rw [exp_neg]
  apply le_of_mul_le_mul_right _ (exp_pos (4*√s))
  rw [inv_mul_cancel₀ (exp_pos _).ne']
  exact (factor a.le).symm.le.trans (mul_le_mul_of_nonneg_left h (small_pos a).le)

lemma power_lower (a : Band x p q) (h : (n:ℝ)*x ≤ 1/8) :
    exp (-12) ≤ small (lap p + lap q)^n := by
  have b : lap p + lap q ≤ 8 := by linarith [lap_le p,lap_le q]
  refine le_trans ?_ (pow_le_pow_left₀ (exp_pos _).le (root_lower a.mass b) n)
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left a.frequency (Nat.cast_nonneg n : (0:ℝ) ≤ n),h]

#print axioms discr_pos
#print axioms discr_upper
#print axioms factor
#print axioms large_gt
#print axioms small_pos
#print axioms small_lt
#print axioms root_eq
#print axioms root_lower
#print axioms power_lower

end YMCS.Marked.FiniteLevel.MixedUV.Axial
