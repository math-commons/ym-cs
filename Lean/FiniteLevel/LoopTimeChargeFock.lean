import LoopTimeChargePin
/-!
# Fock rotation is diagonal in the occupied-subset basis
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

variable [DecidableEq I]

def both (q : I → ℝ) : I ⊕ I → ℝ := Sum.elim (fun i => -q i) (fun i => -q i)

def modes (q : I → ℝ) (s : Space I) := ∑ i ∈ s.2.val, both q i

omit [Fintype I] in
lemma rotate_energy (q : I → ℝ) (t : ℝ) :
    WilsonSlice.rotation (energy q (angle t)) = energy (both q) (angle t) := by
  rw [WilsonSlice.rotation,energy_adj,energy,fromBlocks_diagonal,energy]
  congr 1
  funext i
  cases i <;> rfl

lemma turn_energy (q : I → ℝ) (t : ℝ) :
    turn (energy q (angle t)) = energy (modes q) (angle t) := by
  simp_rw [turn,rotate_energy,energy_sector,energy]
  rw [blockDiagonal'_diagonal]
  rfl

end Charge

#print axioms Charge.rotate_energy
#print axioms Charge.turn_energy

end YMCS.Torus.WilsonLoop.Time
