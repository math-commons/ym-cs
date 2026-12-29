import BulkInfimum
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.Bridge.Chart
noncomputable section
open Vacuum.Forest Vacuum.Forest.Coupling
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {M N D H : Shape} {r n : ℕ} {δ : ℝ} {z : Shape → ℝ}

def reciprocal (M : Shape) := 1/((M 2).val:ℝ) + 1/((M 0).val:ℝ) + 1/((M 1).val:ℝ)
def area (M : Shape) := count M*reciprocal M
def extra (z : Shape → ℝ) (M : Shape) := log (z M)-count M*bulkPrice z

lemma rep (z : Shape → ℝ) (M : Shape) :
    extra z M = count M*(perSite z M-bulkPrice z) := by
  rw [perSite,mul_sub,mul_div_cancel₀ _ (count_pos M).ne',extra]

theorem HeatLimit.surface (h : HeatLimit z) (v : 0 < n)
    (f : Full n D) (d : Half n H) (p : Tall (2*n) M) :
    0 ≤ extra z M ∧ (n:ℝ)^2*extra z M ≤ 2*(2*log (z H)-log (z D))*area M := by
  have t := h.to_bulk v f d p
  rw [rep]
  refine ⟨mul_nonneg (count_pos _).le t.1,?_⟩
  rw [← mul_le_mul_iff_right₀ (by positivity : (0:ℝ) < n)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left t.2 (count_pos M).le).trans_eq ?_)
  · ring
  · unfold spreadCost area reciprocal
    ring

lemma area_pos (M : Shape) : 0 < area M := by
  apply mul_pos (count_pos M)
  unfold reciprocal
  positivity

end
end YMCS.Torus.Bridge.Chart
