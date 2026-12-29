import RootCut
/-! One polynomial weight buys the curvature gain even across the jump.
The price is fixed before the dilation and all periods. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

def gain (r a b : ℝ) := 8*exp (r*8)*b + 16*jumpPrice r a

lemma gain_nn (r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ gain r a b := by
  unfold gain jumpPrice cutPrice
  positivity

lemma two_cases {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 3*(x+1) ≤ y → t ≤ 2*(x+1)*(exp (r*8)*(b/y^2))) (p : t ≤ jumpPrice r a) :
    (y+x)^2*t ≤ gain r a b * (1+x)^2 := by
  have k : 0 ≤ jumpPrice r a := by unfold jumpPrice cutPrice; positivity
  rw [gain,add_mul]
  by_cases u : 3*(x+1) ≤ y
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ (2*y)^2*(2*(x+1)*(exp (r*8)*(b/y^2))) := by
        exact (mul_le_mul_of_nonneg_left (h u) (by positivity : 0 ≤ (y+x)^2)).trans
          (mul_le_mul_of_nonneg_right (by gcongr; linarith) (by positivity))
      _ = 8*exp (r*8)*b * (1+x) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  · apply le_add_of_nonneg_of_le (by positivity)
    calc
      _ ≤ (4*(1+x))^2 * jumpPrice r a := by
        exact (mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ (y+x)^2)).trans
          (mul_le_mul_of_nonneg_right (by gcongr; linarith) k)
      _ = _ := by ring

theorem gain_square (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (s : ∀ y i, mass l r y (A y i) ≤ a/l.val)
    (v : Axial.Bends A r (b/l.val^2)) (i : Axis) :
    (1+gap x o / l.val)^2 * mass l r x (adjusted o A x i) ≤
      gain r a b / l.val^2 * (1+gap x o)^2 := by
  have h := two_cases (gap_nn x o) (by positivity : (0:ℝ) < l.val) ha hb
    (inside o x A hr hb v i) (boundary o x A hr ha s i)
  rw [show 1+gap x o / l.val = (l.val+gap x o)/l.val by field_simp,
    div_pow,div_mul_eq_mul_div,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by positivity)

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
