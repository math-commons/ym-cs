import UniformPeriodic
import UnitPackage

/-! A single complex center works across the physical volumes at
each stopping coupling and depth, with the interacting coefficients
compared on a fixed positive radius. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem quantum_covers {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (p : Setup l τ k) (γ D V : ℝ), 0 < V ∧ RegularCover.JointResult p γ D V := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  exact RegularCover.together (coupled_iteration (by omega) ht x sm k) b ht (surface k)

end YMCS.Descent
