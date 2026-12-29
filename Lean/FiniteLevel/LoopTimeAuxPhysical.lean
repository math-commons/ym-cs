import LoopTimeAuxPulseDet
/-!
# Recovery of the original Wilson adjugate with all temporal spin and seam factors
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

open YMCS.GaugeTime
variable (B C W : T n → Mat I)

lemma change_unit (he : Even (Fintype.card I)) (d : ∀ t, (W t).det = 1) :
    det (change W) = 1 := by
  have p : Even (Fintype.card (I × Fin (n+1))) := by
    rw [Fintype.card_prod]
    exact he.mul_right _
  rw [change,det_fromBlocks_zero₁₂,det_blockDiagonal,Seam.determinant,p.neg_one_pow]
  simp [d]

theorem physical_adj (he : Even (Fintype.card I)) (d : ∀ t, (W t).det = 1)
    (h : ∀ t, (W t)ᴴ * W t = 1) :
    (GaugeTime.dirac B C W).adjugate =
      change W * groupSpin (GaugeTime.raw B C W).adjugate := by
  have u : (groupSpin (GaugeTime.raw B C W)).adjugate = groupSpin (GaugeTime.raw B C W).adjugate :=
    adjugate_submatrix_equiv_self _ _
  rw [← u,← reorder B C W h,adjugate_mul_distrib,← Matrix.mul_assoc,
    mul_adjugate,change_unit _ he d,one_smul,Matrix.one_mul]

end Aux
end Charge

#print axioms Charge.Aux.change_unit
#print axioms Charge.Aux.physical_adj

end YMCS.Torus.WilsonLoop.Time
