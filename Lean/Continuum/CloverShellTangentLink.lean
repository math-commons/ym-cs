import CloverShellTangentExact
/-! Quantitative price for the actual untruncated change of each link. -/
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

abbrev balls (l : ℕ+) (M : Shape) (R : ℝ) : Measure (Modes l M) :=
  YMCS.Conditioned.product volume R

theorem link_price (h : 0 < R) (a : ∀ i, ‖highInput W (t*(2*R)) e i‖ ≤ b)
    (s : 2*b ≤ 1/2) :
    Entries (balls l M R) (fun x => (moved W t x e).val - (U e).val) (16*b) := by
  let T := fun x => turn W t R x e - (1:Block)
  have u : Entries (balls l M R) T (4*(2*b)) :=
    fun i j => ⟨_,turn_price W h a s i j,EventuallyEq.rfl⟩
  have v := u.mul (Entries.link _ (U e))
  intro i j
  have y := v i j
  obtain ⟨g,p,c⟩ := y
  refine ⟨g,p.mono (by linarith),EventuallyEq.trans ?_ c⟩
  filter_upwards [product_ae (l := l) (M := M) volume h] with x d
  change ((moved W t x e).val - (U e).val) i j = (T x * (U e).val) i j
  rw [exact_turn W h d]
  unfold T
  rw [sub_mul,one_mul]

end
end YMCS.Torus.Vacuum.Comparison
