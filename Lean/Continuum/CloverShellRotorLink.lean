import CloverShellRotorMatrices
/-! The full nonlinear displaced links have small weighted cost on the actual window. -/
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

open YMCS.Ward.Path YMCS.Evaluation YMCS.MeanSeries
variable {v : Site (fine l M) → ℝ} {d₀ : ℝ}
theorem weighted_link (h : 0 < R) (u₁ : Lip r v) (p₁ : v e.1 ≤ d₀) (r₀ : 0 ≤ r)
    (a : WilsonFree.Fits (markAt l M) r₀ (highInput W (t*(2*R))) b) (p₀ : 0 < b)
    (s : 2*b ≤ 1/2) :
    LocalEntries (balls l M R) (atFree v) d₀ (fun x => (moved W t x e).val - (U e).val) (16*b) := by
  let T := fun x => turn W t R x e - (1:Block)
  have u : LocalEntries (balls l M R) (atFree v) d₀ T (4*(2*b)) :=
    fun i j => ⟨_,rotation_weight (u := spinAt W (t*(2*R)) R e) p₀ s
      (fun j => weighted_spin W h u₁ p₁ j r₀ a) i j,EventuallyEq.rfl⟩
  have v := u.mul (LocalEntries.link _ _ _ (U e))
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
