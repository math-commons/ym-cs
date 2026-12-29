import UniformSubsequences
import BulkUniform

/-! The pressure subtraction in this statement is the infinite-volume
pressure of the original signed trace at the same lattice cutoff. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.ObservationGrid Torus.Bridge.Chart
open Filter
open scoped Topology

theorem surface (k : ℤ) : SurfaceBound k :=
  surface_bound (uniform_surplus (partition_bounds k).1)

theorem thermodynamic {ι : Type*} {L : Filter ι} {U : ι → Shape}
    (k : ℤ) {β : ℝ} (v : 0 ≤ β)
    (b : ∀ j, Tendsto (fun i => (U i j).val) L atTop) :
    Tendsto (fun i => perSite (bare k β) (U i)) L (𝓝 (bulkPrice (bare k β))) :=
  (signed_heat_limit v k).infinite b

end YMCS.Descent
