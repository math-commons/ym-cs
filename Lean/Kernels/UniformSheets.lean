import UniformThermal
import SheetBoth

/-! A single odd block suffices for an equivalent criterion on actual
center-divided cap integrals. No limit of the separate integrals enters. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.ObservationGrid

theorem fixed_sheet_iff {τ : ℝ} {l : ℕ+} {R : ℝ} {k : ℤ}
    (hl : 2 ≤ l.val) (r : Recipe l τ k) (p : 0 < R) (b : 54*R^3 ≤ r.V) :
    PartitionLimit k ↔ r.testSheets R :=
  r.test_iff hl p b (canonical_profiles k)

theorem stopped_sheets {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (R : ℝ), 0 < R ∧ 54*R^3 ≤ r.V ∧
        (PartitionLimit k ↔ r.testSheets R) := by
  obtain ⟨L,h⟩ := signed_cap ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨_,_,_,m⟩ := h l o b e k
  obtain ⟨r⟩ := recipe m
  obtain ⟨R,p,v⟩ := r.exists_radius
  exact ⟨r,R,p,v,fixed_sheet_iff (by omega) r p v⟩

end YMCS.Descent
