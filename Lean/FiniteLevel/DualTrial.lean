import CapInverse
/-!
# A lower-triangular free trial matrix for the inverse adjoint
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

open WilsonFree.Layers
open Vacuum (defect)
variable {U : Field N} {ε : ℝ}

def dual (N : Shape) := (dirac (1:Field N))ᴴ * base N

lemma dual_zero {i j : State N} (h : key i < key j) : dual N i j = 0 := by
  have p := normal_zero h
  rw [free,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.smul_apply,Matrix.smul_apply,
    Matrix.mul_assoc] at p
  exact (smul_eq_zero.mp ((smul_eq_zero.mp p).resolve_left (by norm_num))).resolve_left
    (by norm_num)

def counter (g : Site N → Frames N) : Kernel N :=
  of fun i j => (Torus.diagonal (g j.1)⁻¹ * dual N) i j

lemma counter_diag {g : Site N → Frames N} (h : ∀ x, g x x = 1)
    {i j : State N} (a : i.1 = j.1) :
    counter g i j = dual N i j := by
  rcases i with ⟨x,c,s⟩
  rcases j with ⟨y,d,t⟩
  change x = y at a
  subst y
  have b := diagonal_left (g x)⁻¹ (dual N) x x s t
  rw [Pi.inv_apply,h,inv_one] at b
  change _ = (1:Block) * _ at b
  rw [Matrix.one_mul] at b
  exact congrFun (congrFun b c) d

lemma counter_zero {g : Site N → Frames N} (h : ∀ x, g x x = 1)
    {i j : State N} (a : key i < key j) : counter g i j = 0 := by
  rcases lt_trichotomy (slot i.1) (slot j.1) with u | u | u
  · rw [counter,of_apply,mul_apply]
    refine sum_eq_zero fun b _ => ?_
    by_cases e : i.1 = b.1
    · rw [dual_zero (i:=b) (j:=j) (key_lt (by rwa [← e])),mul_zero]
    · rw [Torus.diagonal,of_apply,if_neg e,zero_mul]
  · rw [counter_diag h (slot_inj u),dual_zero a]
  · exact absurd (key_lt u) a.not_gt

theorem counter_det {g : Site N → Frames N} (h : ∀ x, g x x = 1) :
    (counter g).det = (dual N).det := by
  letI : LinearOrder (State N) := LinearOrder.lift' key key_inj
  rw [Matrix.det_of_lowerTriangular _ (fun _ _ t => counter_zero h t),
    Matrix.det_of_lowerTriangular _ (fun _ _ t => dual_zero t)]
  exact prod_congr rfl (fun _ _ => counter_diag h rfl)

lemma dual_det (N : Shape) : ‖(dual N).det‖ = ‖(dirac (1:Field N)).det‖^2 := by
  rw [dual,base,det_mul,det_mul,basis_det,mul_one,det_conjTranspose,norm_mul,norm_star,sq]

end LocalDet

#print axioms LocalDet.dual_zero
#print axioms LocalDet.counter_diag
#print axioms LocalDet.counter_zero
#print axioms LocalDet.counter_det
#print axioms LocalDet.dual_det

end FiveBox
end YMCS.Marked.FiniteLevel
