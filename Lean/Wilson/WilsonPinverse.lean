import WilsonCubicPeriod
import BeamHeat
/-!
# A generalized inverse on a possibly singular reflection form
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
abbrev Mat (I : Type) := Matrix I I ℂ

theorem inverse {P : Mat I} (p : P.IsHermitian) :
    ∃ C : Mat I, P*C*P=P := by
  let U := p.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℂ (Mat I) U
  let w := fun i => (p.eigenvalues i:ℂ)
  let D := Matrix.diagonal w
  let K := Matrix.diagonal (fun i => (w i)⁻¹)
  have g : P=e D := p.spectral_theorem
  have j : D*K*D=D := by
    unfold K D
    rw [diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_inv_mul_cancel _
  refine ⟨e K,?_⟩
  rw [g,← map_mul,← map_mul,j]

theorem restores (A : Matrix J I ℂ) (C : Mat I)
    (h : Aᴴ*A*C*(Aᴴ*A)=Aᴴ*A) : A*C*(Aᴴ*A)=A := by
  have y : (Aᴴ*A) * (C*(Aᴴ*A) - 1) = 0 := by
    rw [Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_one,h,sub_self]
  have r := (Matrix.conjTranspose_mul_self_mul_eq_zero _ _).mp y
  rwa [Matrix.mul_sub,← Matrix.mul_assoc,Matrix.mul_one,sub_eq_zero] at r

theorem dual {P C : Mat I} (p : P.IsHermitian) (h : P*C*P=P) : P*Cᴴ*P=P := by
  have e : Pᴴ=P := p
  have r := congrArg Matrix.conjTranspose h
  rwa [conjTranspose_mul,conjTranspose_mul,e,← Matrix.mul_assoc] at r

#print axioms inverse
#print axioms restores
#print axioms dual
end YMCS.Torus.WilsonLoop.Profile.Quadrature
