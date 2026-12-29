import CloverShellRotorPoint
/-! Sum the costs of every displacement coefficient with the chosen physical weight. -/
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

variable {z : ℝ}

def spinAt (z R : ℝ) (e : Edge l M) (x : Modes l M) :=
  fill (offset W z (Slice.wave (pointAt R x))) e

lemma weighted_spin (h : 0 < R) (u : Lip r v) (p : v e.1 ≤ d₀) (a : Axis)
    (s : 0 ≤ r) (f : WilsonFree.Fits (markAt l M) s (highInput W z) b) :
    Weighted μ univ (atFree v) d₀ (fun x => ↑(spinAt W z R e x a)) b := by
  let D := RowSubstitution.w (markAt l M) s {locate e.1}
  have m (n : Slot l M →₀ ℕ) (j : Slot l M) (y : j ∈ n.support) :
      atFree v j.1 ≤ D.val n * d₀ := by
    apply (u.2 e.1 j.1.val.1).trans
    apply mul_le_mul _ p (u.1 _) (SpatialCost.pos D _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Or.inr ⟨j,y,rfl⟩) (Or.inl rfl)) s
  have c := (weighted_cost (@pointAt M l R) (unit_at h) D
    (μ := μ) (fun n j y => weighted_point h j (m n j y)) (highInput W z e a)).mono (f e a)
  simp only [eval_high] at c
  exact c

end
end YMCS.Torus.Vacuum.Comparison
