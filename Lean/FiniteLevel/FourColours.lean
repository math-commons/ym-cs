import ColumnCompare
/-!
# Four SU(2) rotations kill the linear colour perturbation
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Ward.Link
open Vacuum (defect)

def palette : Fin 4 → SU :=
  ![1, Ward.Link.flip 0, Ward.Link.flip 1, Ward.Link.flip 0 * Ward.Link.flip 1]

def spinUp (a g : SU) := a * g * a⁻¹

lemma spin_val (a g : SU) :
    (spinUp a g).val = a.val * g.val * a.val.adjugate := by
  rw [← inv_adjugate]
  rfl

lemma spin_defect (a g : SU) : defect (spinUp a g) = defect g := by
  unfold defect
  change 1 - (a.val * g.val * (a⁻¹).val).trace.re / 2 = _
  rw [conjugated_trace]

lemma spin_identity (g : SU) :
    ∑ p, (spinUp (palette p) g).val = (2:ℂ) • ((g⁻¹).val + g.val) := by
  rw [Fin.sum_univ_four]
  simp only [spin_val,palette,Matrix.cons_val_zero,Matrix.cons_val_one,
    inv_adjugate]
  change (1:Block) * g.val * (1:Block).adjugate +
    half 0 * g.val * (half 0).adjugate + half 1 * g.val * (half 1).adjugate +
    (half 0 * half 1) * g.val * (half 0 * half 1).adjugate = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [half,adjugate_fin_two] <;>
    simp only [vecMul,dotProduct,Fin.sum_univ_two,Matrix.mul_apply] <;>
    simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem spin_sum (g : SU) :
    ∑ p, ((spinUp (palette p) g).val - 1) = (-4 * (defect g:ℂ)) • (1:Block) := by
  rw [sum_sub_distrib,spin_identity,trace_scalar,sum_const,card_univ,Fintype.card_fin,
    ← Complex.coe_smul,smul_smul,← Nat.cast_smul_eq_nsmul ℂ,← sub_smul]
  congr 1
  simp [defect]
  ring

end LocalDet

#print axioms LocalDet.spin_val
#print axioms LocalDet.spin_defect
#print axioms LocalDet.spin_identity
#print axioms LocalDet.spin_sum

end FiveBox
end YMCS.Marked.FiniteLevel
