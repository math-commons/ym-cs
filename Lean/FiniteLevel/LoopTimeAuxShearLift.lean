import LoopTimeAuxErase
/-!
# Exterior shear as an alternating sum of three contractions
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

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

omit [Fintype I] in
lemma single_lift (x y : I) (c : ℂ) (k : ℕ) :
    Fock.lift k (1+Matrix.single x y c) - Fock.lift k (1:Mat I) =
      Fock.lift k (erasePair x y+Matrix.single x y c) - Fock.lift k (erasePair x y) := by
  ext s t
  exact minor_shift (Sector.pick_inj s) (Sector.pick_inj t) x y c

theorem shear_expansion (x y : I) (c : ℂ) :
    exterior (1+Matrix.single x y c) - exterior (1:Mat I) =
      exterior (erasePair x y+Matrix.single x y c) - exterior (erasePair x y) := by
  unfold exterior
  rw [← blockDiagonal'_sub,← blockDiagonal'_sub]
  congr 1
  funext k
  exact single_lift x y c k.val

end Aux
end Charge

#print axioms Charge.Aux.single_lift
#print axioms Charge.Aux.shear_expansion

end YMCS.Torus.WilsonLoop.Time
