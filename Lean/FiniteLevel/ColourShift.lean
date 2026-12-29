import SpatialModel
/-!
# Determinant of a site permutation on the Wilson row
Each site occurs in two colors, so every such permutation has determinant
one. The conventions agree with pullback of link and gauge fields.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Board
open Matrix MeasureTheory WilsonSlice Torus.Vacuum.Forest.Coupling Torus.Bridge
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {S J : Type} [Fintype S] [DecidableEq S] [Fintype J]

open Transport

def coord (p : Equiv.Perm S) : Equiv.Perm (Row S) :=
  Equiv.prodCongrRight (fun _ : Color => p)

def perm (p : Equiv.Perm S) : Mat (Row S) :=
  (1 : Mat (Row S)).submatrix (coord p) id

lemma perm_det (p : Equiv.Perm S) : (perm p).det = 1 := by
  have v : Equiv.Perm.sign (coord p) = 1 := by
    rw [coord,Equiv.Perm.sign_prodCongrRight,Fin.prod_univ_two]
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e <;> simp [e]
  rw [perm,det_permute,v,det_one]
  simp

lemma perm_left (p : Equiv.Perm S) (A : Mat (Row S)) :
    perm p * A = A.submatrix (coord p) id :=
  one_submatrix_mul (coord p) (Equiv.refl _) A

lemma perm_right (p : Equiv.Perm S) (A : Mat (Row S)) :
    A * perm p = A.submatrix id (coord p.symm) :=
  mul_submatrix_one (coord p) id A

lemma perm_add (p r : Equiv.Perm S) : perm p * perm r = perm (p.trans r) := by
  rw [perm_left]
  rfl

omit [Fintype S] in
lemma perm_zero : perm (Equiv.refl S) = 1 := rfl

omit [Fintype S] in
lemma perm_star (p : Equiv.Perm S) : (perm p)ᴴ = perm p.symm := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp only [perm,conjTranspose_apply,submatrix_apply,id_eq,one_apply]
  change star (if (j,p y) = (i,x) then (1:ℂ) else 0) =
    if (i,p.symm x) = (j,y) then 1 else 0
  have e : (j,p y) = (i,x) ↔ (i,p.symm x) = (j,y) := by
    rw [Prod.mk.injEq,Prod.mk.injEq]
    exact and_congr eq_comm (p.apply_eq_iff_eq_symm_apply.trans eq_comm)
  simp [e]

lemma perm_special (p : Equiv.Perm S) : Special (perm p) := by
  refine ⟨perm_det p,?_,?_⟩
  · rw [perm_star,perm_add,Equiv.symm_trans_self,perm_zero]
  rw [perm_star,perm_add,Equiv.self_trans_symm,perm_zero]

lemma perm_carry (p : Equiv.Perm S) {A B : Mat (Row S)}
    (h : ∀ i j, B i j = A (coord p i) (coord p j)) :
    Carries (perm p) A B := by
  unfold Carries
  rw [perm_left,perm_right]
  ext i j
  simp only [submatrix_apply,id_eq,h]
  rw [show coord p.symm = (coord p).symm from rfl,Equiv.apply_symm_apply]

end Board

#print axioms Board.perm_det
#print axioms Board.perm_left
#print axioms Board.perm_right
#print axioms Board.perm_add
#print axioms Board.perm_zero
#print axioms Board.perm_star
#print axioms Board.perm_special
#print axioms Board.perm_carry

end FiveBox
end YMCS.Marked.FiniteLevel
