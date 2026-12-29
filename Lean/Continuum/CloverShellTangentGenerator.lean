import CloverShellTangentPoint
/-! The Lie algebra generator of the full inverse square root displacement in the absolute series algebra. -/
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

open YMCS.AbsoluteSeries

def spin (Y : Axis → HighSeries l M) : Two (HighSeries l M) :=
  let I : HighSeries l M := atom 0 Complex.I
  !![I*Y 0, Y 1 + I*Y 2; -Y 1 + I*Y 2, -(I*Y 0)]

omit [LinearOrder (Free l M)] in
lemma spin_bound {Y : Axis → HighSeries l M} (h : ∀ a, ‖Y a‖ ≤ b) (i j) :
    ‖spin Y i j‖ ≤ 2*b := by
  have c (a) : ‖(atom 0 Complex.I : HighSeries l M)*Y a‖ ≤ b :=
    (norm_mul_le _ _).trans (by simpa only [norm_atom,Complex.norm_I,one_mul] using h a)
  have z := (norm_nonneg _).trans (h 0)
  rw [two_mul]
  fin_cases i <;> fin_cases j <;> simp only [spin]
  · exact (c _).trans (le_add_of_nonneg_right z)
  · exact (norm_add_le _ _).trans (add_le_add (h _) (c _))
  · exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg];exact h _) (c _))
  · exact (norm_neg _).le.trans ((c 0).trans (le_add_of_nonneg_right z))

omit [LinearOrder (Free l M)] in
lemma spin_value (u : Slot l M → ℝ) (h : ∀ i, |u i| ≤ 1) (z : ℝ) (e : Edge l M) :
    read (unitPoint u h) (spin (highInput W z e)) =
      Vacuum.algebra (fill (offset W z (wave u)) e) := by
  have c : evaluate (unitPoint u h) (atom 0 Complex.I) = Complex.I := by
    change Evaluation.test (unitPoint u h) (atom 0 Complex.I) = _
    rw [basis_eval,Value.zero,one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MeanSeries.read,spin,Vacuum.algebra,c,eval_high]

end
end YMCS.Torus.Vacuum.Comparison
