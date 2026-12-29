import CloverShellRotorCoordinate
/-! Normalize the three components of a displacement before exponentiating. -/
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

variable {u : Modes l M → Axis → ℝ}

def divideAxis (b : ℝ) (u : Modes l M → Axis → ℝ) (x : Modes l M) (j : Axis) :=
  u x j / b

lemma divide_weight (p : 0 < b)
    (h : ∀ j, Weighted μ univ (atFree v) d₀ (fun x => ↑(u x j)) b) (j : Axis) :
    Weighted μ univ (atFree v) d₀ (fun x => ↑(divideAxis b u x j)) 1 := by
  simp only [divideAxis,div_eq_mul_inv,Complex.ofReal_mul]
  exact ((h j).mul (Weighted.scalar μ _ _ _ b⁻¹ (by positivity))).mono (mul_inv_cancel₀ p.ne').le

lemma divide_unit (p : 0 < b)
    (h : ∀ j, Weighted μ univ (atFree v) d₀ (fun x => ↑(u x j)) b) (x : Modes l M) (j : Axis) :
    |divideAxis b u x j| ≤ 1 := by
  simpa using (divide_weight p h j).price.bound x

end
end YMCS.Torus.Vacuum.Comparison
