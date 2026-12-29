import RootedIteration
import CubicSource
/-! Uniform cubic decay for the actual history, from the descended
four-dimensional free estimates and the physical Ward comparison. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation VacuumDensity.Mixed
open RootGauge (AllStages)
open Susceptibility.SmoothedStep

theorem cubic_uniform {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val → AllStages l τ 3 := by
  obtain ⟨r,Z,L,hr,hz,g⟩ := via_root ht
  exact ⟨L,fun l o hl t => (g l o hl t).2.1 (cubic_source ht hr hz l)⟩

end YMCS.Descent
