import UniformDoubleCover
import CoverUniform

/-! A single auxiliary angular history on a rectangular common cover.
No thermal estimate or survival test is needed on the auxiliary box. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem uniform_covers {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ level : ℤ, PhysicalCovers l τ level := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e level
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  exact (coupled_iteration (by omega) ht x sm level).covers b ht

end YMCS.Descent
