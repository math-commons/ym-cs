import ProbeRank
/-!
# Represent the matrix-valued slice by a scalar kernel including its finite indices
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
omit [Fintype J] in
lemma all_entries :
    Continuous (fun z : (X × J) × X × J => K.run z.1.1 z.2.1 z.1.2 z.2.2) := by
  have h : Continuous (fun p : (X × X) × J × J => K.run p.1.1 p.1.2 p.2.1 p.2.2) := by
    apply continuous_prod_of_discrete_right.mpr
    intro b
    exact K.cont.matrix_elem b.1 b.2
  exact h.comp ((continuous_fst.fst.prodMk continuous_snd.fst).prodMk
    (continuous_fst.snd.prodMk continuous_snd.snd))

def atoms : Kernel (X × J) Unit where
  run u v := Matrix.of (fun _ _ => K.run u.1 v.1 u.2 v.2)
  cont := continuous_matrix (fun _ _ => K.all_entries)

omit [Fintype J] in
lemma atoms_adj : K.adj.atoms = K.atoms.adj := by
  ext x y i j
  rfl

variable [MeasurableSpace J] [BorelSpace J] [MeasurableSpace X] [CompactSpace X]
  [T2Space X] [BorelSpace X] [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]

abbrev extended (μ : Measure X) : Measure (X × J) := μ.prod Measure.count

omit [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J] in
lemma entry_join (x y : X) (i j : J) :
    (K.join L μ).run x y i j =
      ∫ z, ∑ a, K.run x z i a * L.run z y a j ∂μ := by
  rw [join_eq,mean_entry (K.entry_int L _ _)]
  simp only [Matrix.mul_apply]

theorem atoms_join : (K.join L μ).atoms = K.atoms.join L.atoms (extended μ) := by
  ext x y i j
  change (K.join L μ).run x.1 y.1 x.2 y.2 = _
  rw [K.entry_join,join_eq,mean_entry (K.atoms.entry_int L.atoms _ _)]
  have p : Continuous (fun z : X × J =>
      (K.atoms.run x z * L.atoms.run z y) i j) :=
    ((K.atoms.smooth continuous_const continuous_id).matrix_mul
      (L.atoms.smooth continuous_id continuous_const)).matrix_elem _ _
  rw [extended,integral_prod _ (p.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_count,Matrix.mul_apply,Fintype.sum_unique,atoms,Matrix.of_apply]

end Kernel

#print axioms Kernel.all_entries
#print axioms Kernel.atoms_adj
#print axioms Kernel.entry_join
#print axioms Kernel.atoms_join

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
