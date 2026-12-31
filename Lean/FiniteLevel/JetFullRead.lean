import JetFullLimit
/-!
# An argument measurement need agree with the logarithm only locally
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)
variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P) (u : linearCoords V)

include h hv row u in
theorem local_read (F : (ι → Colour.Triple) → ℝ)
    (ok : ∀ Y, pulse S Y → ‖bulk V P v Y‖ ≤ 1 → F Y = (bulk V P v Y).im) :
    Tendsto (trial F X) (𝓝[≠] 0) (𝓝 (quadratic V P v X).im) := by
  have t := along_zero V P v X h hv row u
  have b := Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one
  have a : ∀ᶠ r : ℝ in 𝓝 0, F (r • X) = (bulk V P v (r • X)).im := by
    filter_upwards [b,t.norm.eventually
      (ge_mem_nhds (by simp : ‖(0:ℂ)‖ < 1))] with r hr e
    exact ok _ (small_pulse X h (by simpa using hr)) e
  have tn : Tendsto (fun r : ℝ => -r) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  refine (observable V P v X h hv row u (fun Y => (bulk V P v Y).im) (fun _ _ => rfl)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds a,mem_nhdsWithin_of_mem_nhds (tn.eventually a)]
    with r p q
  simp only [trial,← neg_smul,p,q]

#print axioms local_read
end YMCS.Curvature.Jet.Sparse
end
