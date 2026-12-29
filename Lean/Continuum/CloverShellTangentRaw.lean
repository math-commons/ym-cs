import CloverShellTangentWilson
/-! In conditional ratios the removed Wilson action is common even for a zero marked center. The displaced determinant stays inside the integral. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

def wilsonHigh (B r : ℝ) (k : ℤ) (F : Field (fine l M) → ℂ) :=
  ∫ X, ((Real.exp (wilsonResidual W B X) * haarSin (offset W (√B)⁻¹ X) : ℝ):ℂ) *
    determinant k (moved W (√B)⁻¹ X) * F (moved W (√B)⁻¹ X) ∂YMCS.Conditioned.product volume r

lemma raw_wilson {B : ℝ} (b : 0 < B) (r : ℝ) (k : ℤ) (F : Field (fine l M) → ℂ) :
    rawHigh W (√B)⁻¹ r (fun Z => density (l.val*B) k Z * F Z) =
    (gauge (l.val*B) U : ℂ) * wilsonHigh W B r k F := by
  rw [rawHigh,wilsonHigh,← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  dsimp only
  rw [mul_right_comm, wilson_move W b]
  simp only [Complex.ofReal_mul]
  ring

lemma wilson_ratio {B : ℝ} (b : 0 < B) (r : ℝ) (k : ℤ) (F G : Field (fine l M) → ℂ) :
    rawHigh W (√B)⁻¹ r (fun Z => density (l.val*B) k Z * F Z) /
      rawHigh W (√B)⁻¹ r (fun Z => density (l.val*B) k Z * G Z) =
    wilsonHigh W B r k F / wilsonHigh W B r k G := by
  rw [raw_wilson W b,raw_wilson W b,mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr
    (gauge_pos _ _).ne')]

end
end YMCS.Torus.Vacuum.Comparison
