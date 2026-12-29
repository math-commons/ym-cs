import CloverShellTangentLocal
/-! Isolate the fluctuation of the full Wilson and heat action, retaining the signed determinant at its displaced argument. -/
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

def wilsonResidual (B : ℝ) (X : Modes l M) :=
  ‖(WithLp.toLp 2 X : Space2 l M)‖^2/2 - B *
    (Slice.bare l M τ Torus.energy V U (offset W (√B)⁻¹ X) -
      Slice.bare l M τ Torus.energy V U 0)

lemma wilson_move {B : ℝ} (p : 0 < B) (k : ℤ) (X : Modes l M) :
    density (l.val*B) k (moved W (√B)⁻¹ X) * adjust W (√B)⁻¹ X =
      ((gauge (l.val*B) U * Real.exp (wilsonResidual W B X) *
        haarSin (offset W (√B)⁻¹ X) : ℝ):ℂ) * determinant k (moved W (√B)⁻¹ X) := by
  let Z := moved W (√B)⁻¹ X
  have e : gauge (l.val*B) Z * Real.exp ((distance l M U V - distance l M Z V)/(τ*((√B)⁻¹)^2))
      * restoreGaussian X = gauge (l.val*B) U * Real.exp (wilsonResidual W B X) := by
    unfold gauge restoreGaussian wilsonResidual Slice.bare
    rw [← Real.exp_add,← Real.exp_add,← Real.exp_add,inv_pow,Real.sq_sqrt p.le]
    simp only [div_eq_mul_inv,_root_.mul_inv_rev,inv_inv,show (0 : Space2 l M).ofLp = 0 from rfl,still]
    unfold Z moved
    congr 1
    have scalar (l B τ z u d e x : ℝ) :
        -(l * B * z) + (d - e)*(B*τ⁻¹) + x =
        -(l * B * u) + (x - B * ((l*z+e*τ⁻¹)-(l*u+d*τ⁻¹))) := by ring
    exact scalar _ _ _ _ _ _ _ _
  rw [density,adjust,← e]
  simp only [Complex.ofReal_mul,Z]
  ring

end
end YMCS.Torus.Vacuum.Comparison
