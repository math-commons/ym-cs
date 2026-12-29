import ColumnMask
/-!
# Unit triangular change of basis by a convergent column series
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

def basis (N : Shape) : Kernel N := of fun i j => ∑' n : ℕ, (mask j ^ n) i j

lemma major (i j : State N) (n : ℕ) :
    ‖(mask j ^ n) i j‖ ≤ (49/50 : ℝ)^n := by
  letI : Nonempty (State N) := ⟨j⟩
  exact (SpectralRows.entryBound _ i j).trans ((norm_pow_le _ _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (mask_norm j) _))

lemma basis_sum (i j : State N) :
    HasSum (fun n : ℕ => (mask j ^ n) i j) (basis N i j) :=
  (Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (49:ℝ)/50 < 1)) (major i j)).hasSum

lemma series_eq (i j : State N) :
    basis N i j - (1 : Kernel N) i j = pick j i * (remainder N * basis N) i j := by
  have s := (hasSum_nat_add_iff' 1).mpr (basis_sum i j)
  simp only [sum_range_one,pow_zero,pow_succ',mul_apply] at s
  have t : HasSum (fun n : ℕ => ∑ a, mask j i a * (mask j^n) a j)
      ((mask j * basis N) i j) := by
    rw [mul_apply]
    exact hasSum_sum (f:=fun a n => mask j i a * (mask j^n) a j)
      (fun a _ => (basis_sum a j).mul_left _)
  rw [s.unique t,mask,Matrix.mul_assoc,diagonal_mul]

lemma fixed {i j : State N} (h : key j ≤ key i) :
    basis N i j = (1 : Kernel N) i j := by
  have u := series_eq i j
  rw [pick,if_neg h.not_gt,zero_mul] at u
  exact sub_eq_zero.mp u

lemma unit_det {T : Kernel N} (h : ∀ i j, key j ≤ key i → T i j = (1 : Kernel N) i j) :
    T.det = 1 := by
  letI : LinearOrder (State N) := LinearOrder.lift' key key_inj
  have t : T.BlockTriangular id := by
    intro i j p
    change key j < key i at p
    rw [h _ _ p.le,one_apply_ne (by intro e; subst j; exact lt_irrefl _ p)]
  rw [Matrix.det_of_upperTriangular t]
  exact prod_eq_one fun i _ => (h i i le_rfl).trans (Matrix.one_apply_eq _)

theorem basis_det (N : Shape) : (basis N).det = 1 :=
  unit_det (fun _ _ h => fixed h)

end LocalDet

#print axioms LocalDet.major
#print axioms LocalDet.basis_sum
#print axioms LocalDet.series_eq
#print axioms LocalDet.fixed
#print axioms LocalDet.unit_det
#print axioms LocalDet.basis_det

end FiveBox
end YMCS.Marked.FiniteLevel
