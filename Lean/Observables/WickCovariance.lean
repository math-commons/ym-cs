import PairHigh

/-!
# The transverse Maxwell covariance at large spatial distance
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
variable {m : ℕ} {R X Y t : ℝ}

def strength : ℝ := 1/(4*π)

lemma strength_pos : 0 < strength := by unfold strength; positivity

def coord (i : Bool) (x y : ℝ) := if i then y else x

def cov (i j : Bool) (x y t : ℝ) : ℝ :=
  let d := x^2+y^2+t^2
  (3*coord i x y*coord j x y/d - if i=j then 1 else 0) * strength/(√d)^3

lemma parallel (i j : Bool) (a : t^2 = 1) :
    cov i j 0 0 t = if i=j then -strength else 0 := by
  cases i <;> cases j <;> simp [cov,coord,a]

lemma coord_bound (i j : Bool) (x y t : ℝ) :
    |coord i x y * coord j x y| ≤ x^2+y^2+t^2 := by
  rw [abs_le]
  cases i <;> cases j <;> simp [coord] <;>
    constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]

lemma bound (i j : Bool) (a : 0 < X^2+Y^2+t^2) :
    |cov i j X Y t| ≤ 4*strength/(√(X^2+Y^2+t^2))^3 := by
  let d := X^2+Y^2+t^2
  have b : |3*coord i X Y*coord j X Y/d| ≤ 3 := by
    rw [abs_div,abs_of_pos (show 0 < d from a),div_le_iff₀ a,mul_assoc,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<3)]
    exact mul_le_mul_of_nonneg_left (coord_bound ..) (by norm_num)
  have c : |if i=j then (1:ℝ) else 0| ≤ 1 := by split <;> norm_num
  unfold cov
  dsimp only
  rw [abs_div,abs_mul,abs_of_pos strength_pos,abs_of_nonneg (by positivity : 0 ≤ (√_)^3)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((abs_sub ..).trans ((add_le_add b c).trans (by norm_num))) strength_pos.le) (by positivity)

#print axioms strength_pos
#print axioms parallel
#print axioms coord_bound
#print axioms bound

end YMCS.Marked.InfiniteBox.FiniteRead.Fusion.Strong.Eight.Wick
