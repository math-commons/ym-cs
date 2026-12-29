import UniformSheets
import TwinActual

/-! Determine the criterion from one actual stopped law on the upper
rectangle, including its canonical continuous logarithm at the identity. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem one_history {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (R : ℝ), 0 < R ∧ 54*R^3 ≤ r.V ∧
        r.validCover R ∧ (PartitionLimit k ↔ r.oneTest R) := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  obtain ⟨r,R,p,q,v⟩ := RegularCover.upper_only (coupled_iteration (by omega) ht x sm k) b ht
  exact ⟨r,R,p,q,v,v.criterion (by omega) p q (canonical_profiles k)⟩

end YMCS.Descent
