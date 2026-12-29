import UniformCoefficients
import SequenceUniform

/-! Positive continuous subsequential limits of the reference-subtracted
canonical Wilson partition at fixed coupling and level. -/
set_option autoImplicit false
namespace YMCS.Descent
open Torus Torus.ObservationGrid

theorem subsequential_partition (k : ℤ) : CompactPrices k := by
  obtain ⟨_,_,x,_,_,_,v,_⟩ := unmarked_reduction (by norm_num : (0:ℝ) < 1) k
  exact x.compact (by omega)

theorem partition_bounds (k : ℤ) : BoxControl k ∧ LocalControl k :=
  ⟨(subsequential_partition k).boxes,(subsequential_partition k).control⟩

theorem from_reduced {R g : ℝ} {k : ℤ} (hR : 0 < R) (q : 0 < g)
    (z : Reduced (thermalNode (R := R)) (partition g k) sizes)
    (u : ∀ n (p : Fin n → Label),
      Reduced (fieldNode (R := R)) (reading g k p) (separated n)) :
    FixedTorusLimit g k R :=
  conditional_limit q ⟨positive_trace k,z,LocalControl.lower (partition_bounds k).2 hR q,u⟩

end YMCS.Descent
