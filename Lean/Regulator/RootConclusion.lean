import RootInduction
/-! The two homogeneous factors can be fixed before either source
estimate is specified. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
noncomputable section
open Cells Prediction YMCS.Ward.Path Real
open YMCS.AnalyticHistory
namespace RootGauge
variable {l : ℕ+} {M N : Shape} {r a b V : ℝ}
    (o x : Site (fine l M)) (A : Links (fine l M) (Row M))

open YMCS.AnalyticHistory.Powers
variable {β τ D Z : ℝ} {F : Field (fine l M) → ℝ} {B : Branch l M β τ F}
    {P : Potential l M} {S : EdgeRows l M}

variable {t : ℝ} (f : AngleSlot M) (e i : AngleSlot (fine l M))
open VacuumDensity Mixed
variable {p : ℕ} {K : ℝ}

theorem consequence (hl : 2 ≤ l.val) (ht : 0 < τ)
    (hr : 0 < r) (hz : 0 ≤ Z) (hd : 0 ≤ D)
    (f : FaceTest l τ r D) (m : Smooth l τ r (Z/l.val)) (w : threshold r Z D < l.val) :
    (Sources l τ r Z 2 → AllStages l τ 3) ∧
    (Sources l τ r Z 3 → AllStages l τ 4) ∧
    (Sources l τ r Z 2 → (AllStages l τ 3 → Sources l τ r Z 3) →
      Uniform l τ 3 ∧ Uniform l τ 4) := by
  obtain ⟨x,y⟩ := both_small (l := l) (r := r) (Z := Z) (D := D) w
  have c : Sources l τ r Z 2 → AllStages l τ 3 :=
    iterate (p := 2) hl ht (by decide) (by decide) hr hz hd f m x
  have q : Sources l τ r Z 3 → AllStages l τ 4 :=
    iterate (p := 3) hl ht (by decide) (by decide) hr hz hd f m y
  refine ⟨c,q,?_⟩
  intro i j
  have a := c i
  have b := q (j a)
  exact ⟨Mixed.cubic a.across,Mixed.quartic b.across⟩

end RootGauge
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
