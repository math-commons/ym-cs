import SectorReturn
/-!
# Dyadic moments after resolving indices and the marginal cost of pair domination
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
variable [MeasurableSpace J] [BorelSpace J] [MeasurableSpace X] [CompactSpace X]
  [T2Space X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
omit [TopologicalSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J] in
lemma individual {I : Type} [Fintype I] {ξ : I → Measure X} [∀ i, IsFiniteMeasure (ξ i)]
    (d : (∑ i, (ξ i).prod (ξ i)) ≤ μ.prod μ) (i : I) : ξ i ≤ μ := by
  rw [← Measure.sum_fintype] at d
  have a := (Measure.le_sum (fun i => (ξ i).prod (ξ i)) i).trans d
  apply Measure.le_iff'.mpr
  intro s
  have u := Measure.le_iff'.mp a (s ×ˢ s)
  simp only [Measure.prod_prod,← sq] at u
  exact le_of_not_gt (fun v => (ENNReal.pow_lt_pow_left (by decide : 2 ≠ 0) v).not_ge u)

theorem indexed_layers (d : ℕ) :
    K.atoms.layers (extended μ) d = (K.layers μ d).atoms := by
  induction d with
  | zero => rfl
  | succ d ih => rw [layers,layers,ih,atoms_square]

theorem indexed_partition (d : ℕ) :
    (K.atoms.layers (extended μ) d).mass (extended μ) = (K.layers μ d).mass μ := by
  rw [indexed_layers,atoms_mass]

end Kernel

#print axioms Kernel.individual
#print axioms Kernel.indexed_layers
#print axioms Kernel.indexed_partition

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
