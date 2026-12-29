import UniformQuantum
import UnitComplete

/-! A finite table of measurements on small boxes determines the
complex normalized identity density on bounded sets of physical periods.
The same reconstruction accepts all the allowed input errors. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem reconstruct_scalar {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (p : Setup l τ k) (γ D V : ℝ), 0 < V ∧ RegularCover.JointResult p γ D V ∧
        RegularCover.AnyPhysical p γ D := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  exact RegularCover.physical_selection (coupled_iteration (by omega) ht x sm k) b ht (surface k)

end YMCS.Descent
