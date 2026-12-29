import UniformSigned
import MaskPressure

/-! The same physical construction on the inner cap of the stopped grid.
The unmarked log-pressure limit still requires fixed-grid convergence. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem signed_cap {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (p : Setup l τ k) (γ D : ℝ), RegularCover.Masked p γ D := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  exact RegularCover.masked (coupled_iteration (by omega) ht x sm k) b ht

end YMCS.Descent
