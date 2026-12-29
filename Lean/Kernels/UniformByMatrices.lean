import UniformDoubleCover
import CellConclusion

set_option autoImplicit false
namespace YMCS.Descent
open Torus.Vacuum.Slice.Continuation.Combined.Axial

theorem uniform_by_matrices {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ level : ℤ, ByMatrices l τ level := by
  obtain ⟨L,h⟩ := uniform_double_cover ht
  exact ⟨L,fun l o b e k => (h l o b e k).by_matrices b ht⟩

end YMCS.Descent
