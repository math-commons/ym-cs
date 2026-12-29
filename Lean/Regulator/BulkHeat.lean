import BulkSpan
set_option autoImplicit false
open Real Finset Filter
open scoped Topology Classical
namespace YMCS.Torus.Bridge.Chart
noncomputable section
open Vacuum.Forest Vacuum.Forest.Coupling
open YMCS.StripPrice YMCS.StripPrice.Cut
variable {M N D H : Shape} {r n : ℕ} {δ : ℝ} {z : Shape → ℝ}

theorem HeatLimit.span (h : HeatLimit z) (v : 0 < n)
    (f : Full n D) (d : Half n H) (p : Tall (2*n) M) (s : M ≤ N) :
    0 ≤ unitP n z M - unitP n z N ∧
    unitP n z M - unitP n z N ≤ spreadCost M n*(2*log (z H)-log (z D)) := by
  cases n with
  | zero => omega
  | succ r =>
    obtain ⟨q,w,t,a⟩ := h
    have m (M : Shape) := (a M).log (q M).ne'
    have b (M : Shape) : Tendsto (fun i => unitP (r+1) (w i) M) atTop
        (𝓝 (unitP (r+1) z M)) := ((m M).div_const _).const_mul _
    have y := (b M).sub (b N)
    exact ⟨ge_of_tendsto y (Eventually.of_forall fun i => ((t i).span f d p s).1),
      le_of_tendsto_of_tendsto y ((((m H).const_mul 2).sub (m D)).const_mul _)
        (Eventually.of_forall fun i => ((t i).span f d p s).2)⟩

def perSite (z : Shape → ℝ) (M : Shape) := log (z M)/count M
def bulkPrice (z : Shape → ℝ) := sInf (perSite z '' {M | Tall 2 M})

lemma per_site (n : ℕ) (z : Shape → ℝ) (M : Shape) :
    unitP n z M = (n:ℝ)^3*perSite z M := rfl

end
end YMCS.Torus.Bridge.Chart
