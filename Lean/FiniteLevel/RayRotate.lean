import RayRank
/-!
# Rotate a four-step trace with two different measures on alternating cuts
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open scoped Matrix.Norms.Operator
attribute [local instance] mENorm
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ]

namespace Kernel
variable (K L R : Kernel X J)

variable {ν : Measure X} [IsFiniteMeasure ν]
theorem mixed_assoc :
    (K.join L μ).join R ν = K.join (L.join R ν) μ := by
  ext x y : 1
  simp_rw [join_eq,pull_right (K.entry_int L _ _),pull_left (L.entry_int R _ _),Matrix.mul_assoc]
  have c : Continuous (fun z : X × X =>
      K.run x z.2 * (L.run z.2 z.1 * R.run z.1 y)) := by fun_prop
  exact integral_integral_swap (c.integrable_of_hasCompactSupport (.of_compactSpace _))

theorem mixed_cycle : (K.join L μ).loop ν = (L.join K ν).loop μ := by
  simp only [loop,join_eq,mean_trace (K.entry_int L _ _),mean_trace (L.entry_int K _ _)]
  have c : Continuous (fun z : X × X => trace (K.run z.1 z.2 * L.run z.2 z.1)) :=
    (K.cont.matrix_mul (L.smooth continuous_snd continuous_fst)).matrix_trace
  rw [integral_integral_swap (c.integrable_of_hasCompactSupport (.of_compactSpace _))]
  exact integral_congr_ae (Eventually.of_forall fun _ =>
    integral_congr_ae (Eventually.of_forall fun _ => trace_mul_comm _ _))

theorem alternating (h : K.adj = K) : (K.square ν).mass μ = (K.square μ).mass ν := by
  apply Complex.ofReal_injective
  rw [← mass_eq,← mass_eq,square_adj,square_adj,square,square,h]
  rw [mixed_assoc,mixed_cycle,mixed_assoc,mixed_assoc,mixed_assoc]

end Kernel

#print axioms Kernel.mixed_assoc
#print axioms Kernel.mixed_cycle
#print axioms Kernel.alternating

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
