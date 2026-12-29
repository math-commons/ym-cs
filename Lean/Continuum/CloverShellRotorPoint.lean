import CloverShellRotorStretch
/-! A weight on physical sites induces the scaled-site weight for interactions and the fine-site weight for displacement letters. -/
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

def Lip {N : Shape} (r : ℝ) (v : Site N → ℝ) :=
  (∀ x, 0 ≤ v x) ∧ ∀ x y, v y ≤ Real.exp (r * dist (locate y) (locate x)) * v x

def atFree (v : Site (fine l M) → ℝ) (i : Free l M) := v i.val.1

omit [LinearOrder (Free l M)] in
lemma at_growth (u : Lip r v) : Growth l M (r*l.val) (atFree v) := by
  refine ⟨fun i => u.1 _,fun i j => ?_⟩
  rw [anchor,anchor,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity),
    ← mul_assoc,show r*(l.val:ℝ)*(1/l.val) = r by field_simp]
  exact u.2 _ _

lemma weighted_point (h : 0 < R) (j : Slot l M) (y : atFree v j.1 ≤ d₀) :
    Weighted μ univ (atFree v) d₀ (fun x => ↑(pointAt R x j)) 1 := by
  have a : Local {j.1} (1/2) (fun x : Modes l M => (pointAt R x j : ℂ)) := by
    refine ⟨by norm_num,?_,fun x => by simpa using half_point h x j,?_⟩
    · unfold pointAt
      apply Complex.measurable_ofReal.comp
      refine Measurable.ite (measurableSet_le (measurable_pi_apply j.1).norm measurable_const)
        ?_ measurable_const
      exact ((PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j.2).measurable.comp (measurable_pi_apply j.1)).div_const _
    · intro x y a
      simp only [pointAt,a j.1 (mem_singleton_self _)]
  exact (a.weighted μ univ (w := atFree v) (d := d₀) (r := 1) le_rfl
    (by simpa using y)).mono (by norm_num)

end
end YMCS.Torus.Vacuum.Comparison
