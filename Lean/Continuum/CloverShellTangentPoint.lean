import CloverShellTangentEvaluate
/-! Reserve a factor two per input letter by evaluating on the half cube. -/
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

def pointAt (R : ℝ) (x : Modes l M) (j : Slot l M) :=
  if ‖x j.1‖ ≤ R then x j.1 j.2 / (2*R) else 0

omit [LinearOrder (Free l M)] in
lemma half_point (h : 0 < R) (x : Modes l M) (j : Slot l M) :
    |pointAt R x j| ≤ 1/2 := by
  rw [pointAt]
  split
  next a =>
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*R),div_le_iff₀ (by positivity),← Real.norm_eq_abs]
    exact ((PiLp.norm_apply_le _ _).trans a).trans_eq (by ring)
  · norm_num

omit [LinearOrder (Free l M)] in
lemma unit_at (h : 0 < R) (x : Modes l M) (j : Slot l M) :
    |pointAt R x j| ≤ 1 := (half_point h x j).trans (by norm_num)

lemma point_price (h : 0 < R) (j : Slot l M) :
    Price μ univ (fun x => ↑(pointAt R x j)) 1 := by
  have a : Local {j.1} (1/2) (fun x : Modes l M => (pointAt R x j : ℂ)) := by
    refine ⟨by norm_num,?_,fun x => by simpa using half_point h x j,?_⟩
    · unfold pointAt
      apply Complex.measurable_ofReal.comp
      refine Measurable.ite (measurableSet_le (measurable_pi_apply j.1).norm measurable_const)
        ?_ measurable_const
      exact ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j.2).measurable.comp (measurable_pi_apply j.1)).div_const _
    · intro x y a
      simp only [pointAt,a j.1 (mem_singleton_self _)]
  exact (a.price μ univ).mono (by norm_num)

end
end YMCS.Torus.Vacuum.Comparison
