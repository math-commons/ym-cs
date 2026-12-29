import UniformSurface
import ScalarComplete

/-! Common-cover price of the stopped scalar with the original Wilson
partition restored. This includes all compatible physical volumes. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem signed_scalar {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (p : Setup l τ k) (γ D : ℝ), RegularCover.FullComparison p γ D := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  exact RegularCover.complete_scalar (coupled_iteration (by omega) ht x sm k) b ht (surface k)

end YMCS.Descent
