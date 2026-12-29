import Descent4G
import CenteredPair
import FixedDepthPrices
/-! Unconditional link and face transport. Alternative sufficient conditions
for the stationary and signed iterations using boundedly many link probes. -/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.ScoreRows.Propagation
open Assembly.Smoothing.MatrixData Continuation VacuumDensity.Mixed
variable {τ : ℝ}

theorem transport (ht : 0 < τ) :
    ∃ r D Z : ℝ, 0 < r ∧ 0 < D ∧ 0 ≤ Z ∧
      ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → FaceTest l τ r D ∧ Smooth l τ r (Z/l.val) := by
  obtain ⟨μ,D,hm,hd,g⟩ := four_G ht
  obtain ⟨γ,Z,hγ,hz,a⟩ := Axial.uniform_links ht hd.le
  have hr := lt_min hγ hm
  refine ⟨_,_,_,hr,hd,hz,?_⟩
  intro l o hl
  have f : FaceTest l τ (min γ μ) D := Assembly.Criterion.face_cut (min_le_right γ μ) (g l o hl)
  exact ⟨f,a (by omega) hr (min_le_left _ _) f⟩

theorem via_pairs (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      PairTest l τ 2 → ∀ level : ℤ, SignedIteration l τ level := by
  obtain ⟨L,a⟩ := two_remaining ht
  refine ⟨L,?_⟩
  intro l o hl e h
  obtain ⟨c,q⟩ := pair_jets (by omega) ht h
  exact a l o hl e c q

theorem via_forces (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      ForceTest l τ 3 → ∀ level : ℤ, SignedIteration l τ level := by
  obtain ⟨L,a⟩ := two_remaining ht
  refine ⟨L,?_⟩
  intro l o hl e h
  obtain ⟨c,q⟩ := both_jets (by omega) ht h
  exact a l o hl e c q

theorem via_change (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 3 ≤ l.val → L < l.val →
      ChangeTest l τ 2 → ∀ level : ℤ, SignedIteration l τ level := by
  obtain ⟨L,a⟩ := via_pairs ht
  exact ⟨L,fun l o hl e h => a l o hl e ((test_iff ht).mp h)⟩

end YMCS.Descent
