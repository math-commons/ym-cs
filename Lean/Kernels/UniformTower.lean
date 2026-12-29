import UniformRecover
import TowerCriterion

/-! One finite common grid suffices for all inputs at every depth
throughout any bounded band of sufficiently large stopping couplings. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem single_grid {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (p : Setup l τ k) (γ D V : ℝ), 0 < V ∧ RegularCover.JointResult p γ D V ∧
        RegularCover.AnyPhysical p γ D ∧ RegularCover.AllBands p γ D := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  exact RegularCover.single_selection (coupled_iteration (by omega) ht x sm k) b ht (surface k)

open Torus.ObservationGrid

/-- Equivalence only. The small oscillation inside a band remains open. -/
theorem grid_criterion {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (P : ℝ → Shape) (V R b : ℝ),
        0 < V ∧ 0 < R ∧ 0 < b ∧ 54*R^3 ≤ r.V ∧ 54*R^3 ≤ V*RegularCover.fraction R ∧
        Certified r P R V b ∧ (PartitionLimit k ↔ r.gridTest R P) := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  exact RegularCover.all_pair_grids (coupled_iteration (by omega) ht x sm k) b ht
    (canonical_profiles k)

end YMCS.Descent
