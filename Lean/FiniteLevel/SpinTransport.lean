import SeamLast
/-!
# Intertwining the one-particle and exterior Wilson rotations
The convention is that R acts on fields. The time link in the
determinant is postmultiplied by the adjoint of R.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Transport
open Matrix Torus.Bridge WilsonSlice
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] {R A B C D : Mat I}

structure Special (R : Mat I) : Prop where
  det : R.det = 1
  left : Rᴴ * R = 1
  right : R * Rᴴ = 1

lemma Special.adj (p : Special R) : Special Rᴴ := by
  refine ⟨by rw [det_conjTranspose,p.det]; simp,?_,?_⟩
  · rw [conjTranspose_conjTranspose,p.right]
  rw [conjTranspose_conjTranspose,p.left]

lemma Special.prod (h : Special A) (g : Special B) : Special (A*B) := by
  refine ⟨by rw [det_mul,h.det,g.det,one_mul],?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,h.left,Matrix.one_mul,g.left]
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc B,g.right,Matrix.one_mul,h.right]

lemma turn_one : turn (1 : Mat I) = 1 := by
  simp only [turn,rotation,conjTranspose_one,fromBlocks_one,Fock.id_sector]
  exact blockDiagonal'_one

omit [DecidableEq I] in
lemma turn_multiply (A B : Mat I) : turn (A * B) = turn B * turn A := by
  have v : rotation (A * B) = rotation B * rotation A := by
    simp [rotation,fromBlocks_multiply]
  simp only [turn,v,← blockDiagonal'_mul,Fock.multiply]

omit [DecidableEq I] in
lemma turn_star (A : Mat I) : turn Aᴴ = (turn A)ᴴ := by
  have v : rotation Aᴴ = (rotation A)ᴴ := by simp [rotation,fromBlocks_conjTranspose]
  simp only [turn,v,blockDiagonal'_conjTranspose,Fock.adjoint]

def Carries (R A B : Mat I) := B * R = R * A

namespace Carries
omit [DecidableEq I] in
lemma product (h : Carries R A B) (g : Carries R C D) : Carries R (A*C) (B*D) := by
  unfold Carries at *
  rw [Matrix.mul_assoc,g,← Matrix.mul_assoc,h,Matrix.mul_assoc]

omit [DecidableEq I] in
lemma sum (h : Carries R A B) (g : Carries R C D) : Carries R (A+C) (B+D) := by
  unfold Carries at *
  rw [Matrix.add_mul,Matrix.mul_add,h,g]

omit [DecidableEq I] in
lemma negative (h : Carries R A B) : Carries R (-A) (-B) := by
  unfold Carries at *
  rw [Matrix.neg_mul,Matrix.mul_neg,h]

lemma star (h : Carries R A B) (s : Special R) : Carries R Aᴴ Bᴴ := by
  have e := congrArg Matrix.conjTranspose (show B * R = R * A from h)
  rw [conjTranspose_mul,conjTranspose_mul] at e
  have v := congrArg (fun T => R * T * R) e
  rw [← Matrix.mul_assoc R Rᴴ,s.right,Matrix.one_mul,Matrix.mul_assoc R (Aᴴ * Rᴴ),
    Matrix.mul_assoc Aᴴ,s.left,Matrix.mul_one] at v
  exact v

lemma inverse (h : Carries R A B) (a : IsUnit A) (b : IsUnit B) :
    Carries R A⁻¹ B⁻¹ := by
  have e := congrArg (fun T => B⁻¹ * T * A⁻¹) (show B*R = R*A from h)
  rw [← Matrix.mul_assoc B⁻¹ B,nonsing_inv_mul B (b.map detMonoidHom),Matrix.one_mul,
    Matrix.mul_assoc B⁻¹,Matrix.mul_assoc R,mul_nonsing_inv A (a.map detMonoidHom),Matrix.mul_one] at e
  exact e.symm

end Carries
end Transport

#print axioms Transport.Special.adj
#print axioms Transport.Special.prod
#print axioms Transport.turn_one
#print axioms Transport.turn_multiply
#print axioms Transport.turn_star
#print axioms Transport.Carries.product
#print axioms Transport.Carries.sum
#print axioms Transport.Carries.negative
#print axioms Transport.Carries.star
#print axioms Transport.Carries.inverse

end FiveBox
end YMCS.Marked.FiniteLevel
