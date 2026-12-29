import LoopTimeAuxClock
/-!
# Every auxiliary inverse coefficient has magnitude exactly one half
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

lemma delay_inv (n : ℕ) : inverseClock n * delay n = 1 := by
  ext ⟨⟨⟩,t⟩ ⟨⟨⟩,s⟩
  rw [delay,Matrix.mul_sub,Matrix.mul_one,Matrix.sub_apply,seam_column]
  cases s using Fin.lastCases with
  | last =>
    simp only [inverseClock,Matrix.of_apply,Seam.move,Equiv.prodCongr_apply,Prod.map_snd,
      finRotate_last,Matrix.one_apply,Prod.mk.injEq,true_and,Fin.le_def,Fin.ext_iff,
      Fin.val_zero,Fin.val_last]
    split_ifs <;> first | omega | norm_num
  | cast s =>
    have a : finRotate (n+1) s.castSucc = s.succ := finRotate_of_lt s.isLt
    simp only [inverseClock,Matrix.of_apply,Seam.move,Equiv.prodCongr_apply,Prod.map_snd,
      a,Matrix.one_apply,Prod.mk.injEq,true_and,Fin.le_def,Fin.ext_iff,
      Fin.val_succ,Fin.val_castSucc,Fin.val_last]
    split_ifs <;> first | omega | norm_num

lemma inv_delay (n : ℕ) : delay n * inverseClock n = 1 :=
  mul_eq_one_comm.mp (delay_inv n)

def halfSign (n : ℕ) := (1:Mat (Clock n)) - inverseClock n

lemma halfSign_eq (i j : Clock n) :
    halfSign n i j = if j.2 < i.2 then -(1:ℂ)/2 else (1:ℂ)/2 := by
  obtain ⟨⟨⟩,i⟩ := i
  obtain ⟨⟨⟩,j⟩ := j
  simp only [halfSign,Matrix.sub_apply,Matrix.one_apply,Prod.mk.injEq,true_and,
    inverseClock,Matrix.of_apply]
  split_ifs <;> first | omega | norm_num

end Aux
end Charge

#print axioms Charge.Aux.delay_inv
#print axioms Charge.Aux.inv_delay
#print axioms Charge.Aux.halfSign_eq

end YMCS.Torus.WilsonLoop.Time
