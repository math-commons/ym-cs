import CloverShellTangentBase
/-! Remove the stationary factor on the actual product chart, including each inherited signed insertion. -/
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

open Slice.Continuation YMCS.Marked.Shell.MarkFlow
variable {R : Field (fine l M) → ℝ} {E : Branch l M β τ R}
    {s : Layer t} {w : Allowance} {B : ℝ}

lemma high_factor (b : 0 < B) (h : WindowStep w s.next E D (√B)⁻¹ (widthAt ε B))
    (v : V ∈ region M s.next) (F : Field (fine l M) → ℂ) :
    let Z := Classical.choice (h.forms V v)
    highIntegral B ε h F V =
      (common volume Z (√B)⁻¹ (B^ε) : ℂ) * rawHigh Z (√B)⁻¹ (B^ε) F := by
  let Z := Classical.choice (h.forms V v)
  rw [highIntegral,dif_pos v]
  dsimp only
  rw [rawHigh,← integral_const_mul,← integral_smul]
  apply integral_congr_ae
  refine Eventually.of_forall fun X => ?_
  dsimp only
  rw [← heat_at τ b,center_ratio (E.center V) (displaced Z (√B)⁻¹ X) V τ (√B)⁻¹]
  simp only [common,adjust,moved,displaced,Complex.real_smul,Complex.ofReal_mul]
  ring

theorem high_ratio (b : 0 < B) (h : WindowStep w s.next E D (√B)⁻¹ (widthAt ε B))
    (v : V ∈ region M s.next) (F G : Field (fine l M) → ℂ) :
    let Z := Classical.choice (h.forms V v)
    highIntegral B ε h F V / highIntegral B ε h G V =
      rawHigh Z (√B)⁻¹ (B^ε) F / rawHigh Z (√B)⁻¹ (B^ε) G := by
  let Z := Classical.choice (h.forms V v)
  have a := common_pos Z volume (inv_pos.mpr (Real.sqrt_pos.mpr b)) (Real.rpow_pos_of_pos b ε)
  rw [high_factor b h v F,high_factor b h v G]
  exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr a.ne')

end
end YMCS.Torus.Vacuum.Comparison
