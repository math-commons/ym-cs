import BulkOrder
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.Bridge.Chart
noncomputable section
open Vacuum.Forest Vacuum.Forest.Coupling
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {M N D H : Shape} {r n : ℕ} {δ : ℝ} {z : Shape → ℝ}

theorem HeatLimit.to_bulk (h : HeatLimit z) (v : 0 < n)
    (f : Full n D) (d : Half n H) (p : Tall (2*n) M) :
    0 ≤ perSite z M - bulkPrice z ∧ (n:ℝ)^3*(perSite z M - bulkPrice z) ≤
      spreadCost M n*(2*log (z H)-log (z D)) := by
  have k : Tall 2 M := fun i => le_trans (by omega : 2 ≤ 2*n) (p i)
  refine ⟨sub_nonneg.mpr (h.floor k),?_⟩
  rw [← le_div_iff₀' (by positivity : (0:ℝ) < n^3),sub_le_comm]
  apply le_csInf
  · exact ⟨_,M,k,rfl⟩
  rintro _ ⟨N,w,rfl⟩
  refine le_trans ?_ (h.order w (le_sup_right : N ≤ M ⊔ N))
  rw [sub_le_comm,le_div_iff₀' (by positivity : (0:ℝ) < n^3),mul_sub]
  exact (h.span v f d p (le_sup_left : M ≤ M ⊔ N)).2

end
end YMCS.Torus.Bridge.Chart
