import AtomicWall
/-!
# Resolving the spin labels preserves both partition values and all wall totals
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
variable [TopologicalSpace J] [DiscreteTopology J]

namespace Kernel
variable (K L : Kernel X J)

lemma atoms_trace (x : X) :
    (∑ i : J, trace (K.atoms.run (x,i) (x,i))) = trace (K.run x x) := by
  simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_unique,atoms,Matrix.of_apply]

variable [MeasurableSpace J] [BorelSpace J] [MeasurableSpace X] [CompactSpace X]
  [T2Space X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]

theorem atoms_diag (x : X) :
    ∑ i : J, K.atoms.diagonal (extended μ) (x,i) = K.diagonal μ x := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,← K.diag_trace,← (K.adj.join K μ).atoms_trace,atoms_join,atoms_adj]
  simp only [diag_trace]

theorem atoms_mass : K.atoms.mass (extended μ) = K.mass μ := by
  have p := K.atoms.diag_cont (μ:=extended μ)
  unfold mass
  rw [integral_prod _ (continuous_int p)]
  simp only [integral_count,atoms_diag]

theorem atoms_square : K.atoms.square (extended μ) = (K.square μ).atoms := by
  rw [square,square,atoms_join,atoms_adj]

theorem atoms_overlap : overlap K.atoms (extended μ) = overlap K μ := by
  change (K.atoms.square (extended μ)).mass (extended μ) = (K.square μ).mass μ
  rw [atoms_square,atoms_mass]

end Kernel

#print axioms Kernel.atoms_trace
#print axioms Kernel.atoms_diag
#print axioms Kernel.atoms_mass
#print axioms Kernel.atoms_square
#print axioms Kernel.atoms_overlap

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
