import RectPackage
import UniformCovers

/-! The signed scalar comparison is proved for the Wilson histories,
with one calibration across the physical volumes and all depths. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum
open Torus.Vacuum.Slice.Continuation.Combined.Axial

open RegularCover

theorem signed_return {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (p : Setup l τ k) (γ D : ℝ), PhysicalResult p γ D := by
  obtain ⟨L,h⟩ := uniform_covers ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨p,_,γ,D,_,_,_,_,_,_,budget,q,_⟩ := h l o b e k
  exact ⟨p,γ,D,RegularCover.physical b ht budget q⟩

theorem signed_volumes {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (p : Setup l τ k) (γ D : ℝ), SignedComparison p γ D := by
  obtain ⟨L,h⟩ := signed_return ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨p,γ,D,q⟩ := h l o b e k
  exact ⟨p,γ,D,q.scalar⟩

theorem uniform_signed {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ p : Setup l τ k, UniformMass p := by
  obtain ⟨L,h⟩ := signed_volumes ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨p,_,_,_,_,_,_,_,_,_,_,u⟩ := h l o b e k
  exact ⟨p,u.bounded⟩

end YMCS.Descent
