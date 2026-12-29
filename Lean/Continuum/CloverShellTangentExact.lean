import CloverShellTangentBlock
/-! The half-cube extension agrees exactly with the physical displacement throughout the conditioned product. -/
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

open YMCS.Marked.Patch YMCS.MeanSeries YMCS.Evaluation
variable [LinearOrder (Free l M)] {μ : Measure (Modes l M)}
    {R b : ℝ} {e : Edge l M}

omit [LinearOrder (Free l M)] in
lemma exact_point (h : 0 < R) {x : Modes l M} (s : ∀ i, ‖x i‖ ≤ R) :
    offset W (t*(2*R)) (Slice.wave (pointAt R x)) = offset W t x := by
  have z : (2*R) • (WithLp.toLp 2 (Slice.wave (pointAt R x)) : Space2 l M) =
      WithLp.toLp 2 x := by
    ext i a
    change 2*R * pointAt R x (i,a) = x i a
    rw [pointAt,if_pos (s i),mul_div_cancel₀ _ (by positivity)]
  simp only [offset,mul_smul,← map_smul,z]

omit [LinearOrder (Free l M)] in
lemma exact_turn (h : 0 < R) {x : Modes l M} (s : ∀ i, ‖x i‖ ≤ R) (e : Edge l M) :
    (moved W t x e).val = turn W t R x e * (U e).val := by
  rw [turn,exact_point W h s]
  change (displace l M U _ e).val = (Angular.put (fill (offset W t x) e)).val * _
  rw [displace,fill]
  split
  · rw [Angular.put_zero]
    exact (one_mul (U e).val).symm
  · rfl

end
end YMCS.Torus.Vacuum.Comparison
