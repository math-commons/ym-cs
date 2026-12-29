import CubicUniform
import QuarticSource
/-! The degree-three and degree-four bounds and the unmarked
signed iteration. The block threshold is chosen before the source
rates, and the level before the signed smallness parameters. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation VacuumDensity.Mixed
open RootGauge (AllStages)
open Susceptibility.SmoothedStep
open VacuumDensity

theorem uniform_iteration {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      AllStages l τ 3 ∧ AllStages l τ 4 ∧ Uniform l τ 3 ∧ Uniform l τ 4 ∧
      ∀ level : ℤ, SignedIteration l τ level := by
  obtain ⟨r,Z,L,hr,hz,g⟩ := via_root ht
  refine ⟨L,fun l o hl e => ?_⟩
  obtain ⟨_,c,q,a⟩ := g l o hl e
  have i := cubic_source ht hr hz l
  have j : AllStages l τ 3 → RootGauge.Sources l τ r Z 3 := quartic_source ht hr hz
  have h₃ := c i
  have h₄ := q (j h₃)
  exact ⟨h₃,h₄,Mixed.cubic h₃.across,Mixed.quartic h₄.across,a i j⟩

end YMCS.Descent
