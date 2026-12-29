import FusionPackets
/-!
# A telescoping budget for one close pair across all inverse couplings
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}


def width (x : ℝ) := x / (1+x)^2
def upper (x : ℝ) := 2 / (1+x)

lemma width_nn (a : 0 ≤ x) : 0 ≤ width x := by unfold width; positivity

lemma width_le (a : 0 ≤ x) : width x ≤ x := by
  exact div_le_self a (one_le_pow₀ (by linarith))

lemma width_pos (a : 0 < x) : 0 < width x := by unfold width; positivity

lemma dilate (a : 0 ≤ x) (e : 1 ≤ l) : width (l*x) ≤ l * width x := by
  rw [width,width,← mul_div_assoc]
  have u : 1+x ≤ 1+l*x := by nlinarith
  exact div_le_div_of_nonneg_left (by nlinarith) (by positivity)
    (pow_le_pow_left₀ (by positivity) u 2)

lemma upper_pos (a : 0 ≤ x) : 0 < upper x := by unfold upper; positivity
lemma upper_le (a : 0 ≤ x) : upper x ≤ 2 := div_le_self (by norm_num) (by linarith)

lemma step_width (a : 0 ≤ x) (e : 2 ≤ l) :
    width x + upper (l*x) ≤ upper x := by
  have el : 0 < l := by linarith
  unfold width upper
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right e a,mul_le_mul_of_nonneg_right e (sq_nonneg x)]

def grid (l F : ℝ) (i : ℕ) := F * l^i

lemma grid_zero (l F : ℝ) : grid l F 0 = F := by simp [grid]
lemma grid_next (l F : ℝ) (i : ℕ) : grid l F (i+1) = l * grid l F i := by
  simp only [grid,pow_succ]
  ring

lemma floor (p : 0 < F) (e : 1 ≤ l) (i : ℕ) : F ≤ grid l F i :=
  le_mul_of_one_le_right p.le (one_le_pow₀ e)

lemma total (a : 0 ≤ d) (p : 0 < F) (e : 2 ≤ l) (n : ℕ) :
    ∑ j ∈ range n, width (d * grid l F j) ≤ 2 := by
  have u (i) := p.trans_le (floor p (by linarith : 1 ≤ l) i)
  have bound : (∑ j ∈ range n, width (d * grid l F j)) + upper (d * grid l F n) ≤
      upper (d*F) := by
    induction n with
    | zero => simp [grid_zero]
    | succ n ih =>
      rw [sum_range_succ,grid_next,mul_left_comm d l,add_assoc]
      exact (add_le_add_right (step_width (mul_nonneg a (u n).le) e) _).trans ih
  exact (le_add_of_nonneg_right (upper_pos (mul_nonneg a (u n).le)).le).trans
    (bound.trans (upper_le (mul_nonneg a p.le)))

#print axioms width_nn
#print axioms width_le
#print axioms width_pos
#print axioms dilate
#print axioms upper_pos
#print axioms upper_le
#print axioms step_width
#print axioms grid_zero
#print axioms grid_next
#print axioms floor
#print axioms total

end YMCS.Marked.FiniteLevel.MixedUV.Shell
