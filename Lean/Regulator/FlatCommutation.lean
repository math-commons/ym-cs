import FlatTranslation
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Torus.WilsonFlat
noncomputable section
variable {N : Shape} {U : Field N} {ι : Type} [Fintype ι] [DecidableEq ι]

open Vacuum Vacuum.Forest
open scoped Matrix.Norms.L2Operator

lemma parallel (h : energy U = 0) (x : Site N) (i j : Axis) :
    U (x,i)*U (step x i,j) = U (x,j)*U (step x j,i) := by
  have m := flat_cyclic U (le_refl 0) (fun e => (one_cost U e).trans_eq h) x i j
  have k : defect (face U x i j) = 0 := le_antisymm m (db _)
  have q : (face U x i j) = 1 := by
    have p : ‖(face U x i j).val - 1‖^2 = 0 := (wilson_norm _).trans (by rw [show
      (1-(face U x i j).val.trace.re / 2) = 0 from k,mul_zero])
    exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp p)))
  unfold face at q
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at q
  exact q

theorem commute (h : energy U = 0) (i j : Axis) :
    Commute (T U i) (T U j) := by
  by_cases b : i = j
  · subst j; exact Commute.refl _
  change T U i * T U j = T U j * T U i
  apply slot_ext
  intro x y
  rw [line,line,slot_T,slot_T,channel,channel,WilsonFree.sign_swap x b,
    WilsonFree.sign_swap x (Ne.symm b),steps x i j]
  split
  · rw [Matrix.mul_smul,Matrix.mul_smul,smul_smul,smul_smul,mul_comm (seam x i)]
    exact congrArg (fun z : SU => (seam x j * seam x i) • z.val) (parallel h x i j)
  · simp
end
end YMCS.Torus.WilsonFlat
