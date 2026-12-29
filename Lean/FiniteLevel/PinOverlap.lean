import JumpAggregate
/-!
# Pointwise inner products of two pinned operators give a nonnegative kernel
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

lemma left_pin (x y z : X) :
    (K.adj.join (K.pin y) μ).run x z = (K.square μ).run x y * (K.run z y)ᴴ := by
  rw [square,join_eq,join_eq,pull_right (K.adj.entry_int K x y)]
  simp only [pin,Matrix.mul_assoc]

lemma sandwich_pin (x y : X) :
    ((K.adj.join (K.pin y) μ).join K μ).run x x =
      (K.square μ).run x y * (K.square μ).run y x := by
  rw [join_eq]
  simp_rw [left_pin,Matrix.mul_assoc]
  rw [square,join_eq,join_eq,pull_left (K.adj.entry_int K y x)]
  rfl

theorem pin_overlap (x y : X) :
    (K.pin x).pairing (K.pin y) μ = size ((K.square μ).run y x) := by
  have a : (K.square μ).run x y = ((K.square μ).run y x)ᴴ := by
    exact congrArg (fun L => L.run x y) (K.square_adj (μ:=μ)).symm
  rw [pin_trace,sandwich_pin,a]
  rfl

theorem pointwise (x y : X) :
    size ((K.square μ).run y x) ≤ K.diagonal μ x * K.diagonal μ y := by
  rw [← K.pin_overlap]
  have u := (K.pin x).cs (K.pin y) (μ:=μ)
  apply le_of_sq_le_sq _ (mul_nonneg (K.diag_nn _) (K.diag_nn _))
  rw [mul_pow]
  exact u.trans (mul_le_mul (K.pin_bound x) (K.pin_bound y)
    (mass_nn _) (sq_nonneg _))

end Kernel

#print axioms Kernel.left_pin
#print axioms Kernel.sandwich_pin
#print axioms Kernel.pin_overlap
#print axioms Kernel.pointwise

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
