import UniformPressure
import RayChoice

/-! Conditional reduction of the canonical unmarked torus limit to
fixed finite-dimensional integrals, using two ordinary odd refinements. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.ObservationGrid

theorem unmarked_reduction {τ : ℝ} (ht : 0 < τ) (k : ℤ) :
    ∃ (l m : ℕ+) (x : Recipe l τ k) (y : Recipe m τ k),
      Odd l.val ∧ Odd m.val ∧ 32 ≤ l.val ∧ 32 ≤ m.val ∧ Nat.Coprime l.val m.val ∧
      (x.test → y.test → PartitionLimit k) := by
  obtain ⟨L,h⟩ := signed_cap ht
  obtain ⟨l,m,_,_,v,u,o,j,c⟩ := Refinements.odd_blocks (max L 32)
  have s : 32 ≤ l.val := by exact_mod_cast (le_max_right L 32).trans v.le
  have t : 32 ≤ m.val := by exact_mod_cast (le_max_right L 32).trans u.le
  obtain ⟨_,_,_,q⟩ := h l o s ((le_max_left _ _).trans_lt v) k
  obtain ⟨_,_,_,r⟩ := h m j t ((le_max_left _ _).trans_lt u) k
  obtain ⟨x⟩ := recipe q
  obtain ⟨y⟩ := recipe r
  exact ⟨l,m,x,y,o,j,s,t,c,x.sufficient y (by omega) (by omega) c⟩

end YMCS.Descent
