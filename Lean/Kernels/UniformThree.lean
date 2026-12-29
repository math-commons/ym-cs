import UniformIteration
import TripleInputs
/-! The three unmarked histories for the actual Wilson regulator.
The choice of odd block is independent of the Chern–Simons level.
The small-field parameters are chosen after the level. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation Continuation.Combined

theorem uniform_three {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      ∀ level : ℤ, TripleIteration l τ level := by
  obtain ⟨L₁,step⟩ := uniform_iteration ht
  obtain ⟨μ,D,hm,hd,faces⟩ := four_G ht
  obtain ⟨_,L₂,_,apply⟩ := triple_inputs ht hd.le
  refine ⟨max L₁ L₂,?_⟩
  intro l o hl e
  obtain ⟨a,b⟩ := max_lt_iff.mp e
  obtain ⟨_,_,c,q,_⟩ := step l o hl a
  exact triple_iteration (apply l b ⟨μ,hm,faces l o hl⟩ c q)

end YMCS.Descent
