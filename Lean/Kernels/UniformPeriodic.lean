import UniformUpper
import OrbitCap

/-! The periodic weight is defined from the infinite-volume logarithm
at fixed cutoff and depth. It returns the stopped Wilson law on the
small-volume range and gives an equivalent scalar test for uniqueness. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.Vacuum Torus.ObservationGrid
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover

theorem common_period {τ : ℝ} (ht : 0 < τ) :
    ∃ L : ℝ, ∀ l : ℕ+, Odd l.val → 32 ≤ l.val → L < l.val →
      ∀ k : ℤ, ∃ (r : Recipe l τ k) (V R : ℝ), 0 < V ∧ 0 < R ∧
        54*R^3 ≤ r.V ∧ 54*R^3 ≤ V*fraction R ∧
        CommonPeriod r.setup r.γ r.D V ∧ (PartitionLimit k ↔ r.periodTest R) := by
  obtain ⟨L,h⟩ := uniform_smooth_input ht
  refine ⟨L,?_⟩
  intro l o b e k
  obtain ⟨⟨_,x⟩,sm⟩ := h l o b e
  obtain ⟨r,V,R,v,p,i,j,u⟩ := common_with_cap (coupled_iteration (by omega) ht x sm k) b ht
  obtain ⟨z,m,n⟩ := u.2
  exact ⟨r,V,R,v,p,i,j,u,Recipe.period_iff (by omega) n m p i j (canonical_profiles k)⟩

end YMCS.Descent
