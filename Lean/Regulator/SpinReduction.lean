import FlatDifference
open Matrix Filter Finset
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Torus.WilsonFlat
noncomputable section
variable {N : Shape} {U : Field N} {ι : Type} [Fintype ι] [DecidableEq ι]

open Complex (I)

def A (U : Field N) := even U + odd U 2
def B (U : Field N) := -(I • odd U 0) - odd U 1
def C (U : Field N) := I • odd U 0 - odd U 1
def D (U : Field N) := even U - odd U 2

lemma even_odd (h : energy U = 0) (i : Axis) : Commute (even U) (odd U i) := by
  unfold even
  refine Commute.sub_left ?_ ((Commute.one_left _).add_left (Commute.one_left _))
  exact Commute.sum_left _ _ _ fun j _ => pass_lap j (pass_odd i (commute h i j)).symm

lemma both (h : energy U = 0) (i j : Axis) : Commute (odd U i) (odd U j) :=
  pass_odd i (pass_odd j (commute h j i)).symm

lemma lower (h : energy U = 0) : Commute (C U) (D U) := by
  have k (i : Axis) : Commute (odd U i) (D U) :=
    (even_odd h i).symm.sub_right (both h i 2)
  exact ((k 0).smul_left I).sub_left (k 1)

lemma diagonal (h : energy U = 0) :
    A U * D U = even U * even U - odd U 2 * odd U 2 := by
  simp only [A,D,mul_sub,add_mul,(even_odd h 2).eq]
  abel

lemma offdiag (h : energy U = 0) :
    B U * C U = odd U 0 * odd U 0 + odd U 1 * odd U 1 := by
  have k := ((both h 0 1).smul_left I).eq
  have m : (I • odd U 0)*(I • odd U 0) = -(odd U 0*odd U 0) := by
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,neg_one_smul]
  rw [B,C,sub_mul,mul_sub,mul_sub,neg_mul,neg_mul,m,k]
  abel

def reduced (U : Field N) :=
  (4 : ℕ) • (1 : Space N) +
    (2 : ℕ) • (lap U 0 * lap U 1 + lap U 0 * lap U 2 + lap U 1 * lap U 2)

theorem blocks (h : energy U = 0) :
    (fromBlocks (A U) (B U) (C U) (D U)).det = (reduced U).det := by
  have e (i : Axis) : lap U i * lap U i - (4 : ℕ) • lap U i = odd U i * odd U i :=
    sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp (odd_square U i)).trans (add_comm _ _))
  rw [commuting_blocks _ _ _ _ (lower h),diagonal h,offdiag h,even_square h,e,e,e,reduced]
  congr 1
  abel
end
end YMCS.Torus.WilsonFlat
