import RayTest
/-!
# Recover the signed pair comparison by variance of the actual resolved half slab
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

open Plane CapSignal SiteCut.MomentCap
variable (n m j : ℕ)

variable [DecidableEq J] {l : ℕ} {F : AllMat (Row (spatial n m j)) → Mat J}
  (h : Amplifies (fun z => z^l) F)

variable [TopologicalSpace J] [DiscreteTopology J] [MeasurableSpace J] [BorelSpace J]
def columns := (half n m j h).atoms
abbrev indexLaw (J : Type) [MeasurableSpace J] :=
  (sides (spatial n m j)).prod (Measure.count (α:=J))

omit [MeasurableSpace J] [BorelSpace J] in
theorem columns_symm : (columns n m j h).adj = columns n m j h := by
  rw [columns,← Kernel.atoms_adj,half_symm]

theorem columns_mass :
    (columns n m j h).mass (indexLaw n m j J) = CapSignal.part (regularGrid m) l n 1 j := by
  rw [first_reading n m j h]
  exact Kernel.atoms_mass _

theorem columns_square :
    ((columns n m j h).square (indexLaw n m j J)).mass (indexLaw n m j J) =
      CapSignal.part (regularGrid m) l n 2 j := by
  rw [second_reading n m j h]
  exact Kernel.atoms_overlap _

theorem columns_iff (b : ℝ) :
    (columns n m j h).concentrated (indexLaw n m j J)
      ((1-b) * CapSignal.part (regularGrid m) l n 1 j ^ 2) ↔
      b * CapSignal.part (regularGrid m) l n 1 j ^ 2 < CapSignal.part (regularGrid m) l n 2 j := by
  rw [Kernel.concentrated_iff _ (columns_symm n m j h),columns_mass,columns_square]
  constructor <;> intro u <;> linarith only [u]

#print axioms columns_symm
#print axioms columns_mass
#print axioms columns_square
#print axioms columns_iff

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
