import CloverShellStationActual
/-! Keep the insertion at its displaced site, so no nonvanishing of a marked density at the center is necessary. -/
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

def rawHigh (t r : ℝ) (F : Field (fine l M) → ℂ) :=
  ∫ X, F (moved W t X) * adjust W t X ∂YMCS.Conditioned.product volume r

lemma raw_factor (j : Identifies D W t r) (p : 0 < t) (d : 0 < r) (h : Admitted F) :
    D.cut.applyK (heat τ t) F V =
      (common volume W t r : ℂ) * rawHigh W t r F := by
  rw [j.integral volume p d h,rawHigh,← integral_const_mul,← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  dsimp only
  rw [center_ratio U (displaced W t X) V τ t]
  simp only [common,adjust,moved,displaced,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem raw_ratio (j : Identifies D W t r) (p : 0 < t) (d : 0 < r)
    (f : Admitted F) (g : Admitted G) :
    D.cut.applyK (heat τ t) F V / D.cut.applyK (heat τ t) G V =
      rawHigh W t r F / rawHigh W t r G := by
  rw [raw_factor W j p d f,raw_factor W j p d g,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (common_pos W volume p d).ne')]

end
end YMCS.Torus.Vacuum.Comparison
