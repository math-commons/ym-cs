import DescentIteration
import RootConclusion
/-! The free transport theorem discharges both contraction inequalities,
before specifying the size or rate of the inhomogeneous estimates. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation VacuumDensity.Mixed
open RootGauge (Sources AllStages)

theorem via_root {τ : ℝ} (ht : 0 < τ) :
    ∃ r Z L : ℝ, 0 < r ∧ 0 ≤ Z ∧ ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      Smooth l τ r (Z/l.val) ∧
      (Sources l τ r Z 2 → AllStages l τ 3) ∧
      (Sources l τ r Z 3 → AllStages l τ 4) ∧
      (Sources l τ r Z 2 → (AllStages l τ 3 → Sources l τ r Z 3) →
        ∀ level : ℤ, SignedIteration l τ level) := by
  obtain ⟨r,D,Z,hr,hd,hz,g⟩ := transport ht
  obtain ⟨L,a⟩ := two_remaining ht
  refine ⟨r,Z,max L (RootGauge.threshold r Z D),hr,hz,?_⟩
  intro l o hl e
  obtain ⟨w,u⟩ := max_lt_iff.mp e
  obtain ⟨k,m⟩ := g l o hl
  obtain ⟨c,q,p⟩ := RootGauge.consequence (by omega) ht hr hz hd.le k m u
  refine ⟨m,c,q,?_⟩
  intro i j
  exact a l o hl w (p i j).1 (p i j).2

end YMCS.Descent
