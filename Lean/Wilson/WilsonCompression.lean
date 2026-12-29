import WilsonPinverse
/-!
# A positive shift on the finite reflection columns, without a determinant assumption
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]


theorem shifted {A B : Matrix J I ℂ} {Q : Mat I} (e : Q=Bᴴ*A) (p : Q.PosSemidef) :
    ∃ T : Mat J, T.PosSemidef ∧ Aᴴ*T*A=Q ∧
      ∀ i j : I, (∀ k, Q k i = (Aᴴ*A) k j) → ∀ r, (T*A) r i = A r j := by
  let P := Aᴴ*A
  have ps := Matrix.isHermitian_conjTranspose_mul_self A
  obtain ⟨C,h⟩ := inverse ps
  let T := A*C*Q*(A*C)ᴴ
  have back := restores A C h
  have back' := restores A Cᴴ (dual ps h)
  have right : Q*Cᴴ*P=Q := by
    rw [e,Matrix.mul_assoc Bᴴ A,Matrix.mul_assoc Bᴴ,back']
  have left : P*C*Q=Q := by
    have s : Qᴴ=Q := p.isHermitian
    have j : Pᴴ=P := ps
    have u := congrArg Matrix.conjTranspose right
    rwa [conjTranspose_mul,j,conjTranspose_mul Q,conjTranspose_conjTranspose,s,
      ← Matrix.mul_assoc] at u
  have roll : T*A=A*C*Q := by
    rw [show T=A*C*Q*(A*C)ᴴ from rfl,conjTranspose_mul,Matrix.mul_assoc _ (Cᴴ*Aᴴ),
      Matrix.mul_assoc Cᴴ]
    rw [Matrix.mul_assoc (A*C),← Matrix.mul_assoc Q,right]
  refine ⟨T,p.mul_mul_conjTranspose_same (A*C),?_,?_⟩
  · rw [Matrix.mul_assoc,roll,← Matrix.mul_assoc Aᴴ,← Matrix.mul_assoc Aᴴ,left]
  intro i j m r
  rw [roll,mul_apply]
  simp_rw [m]
  rw [← Matrix.mul_apply,back]

#print axioms shifted
end YMCS.Torus.WilsonLoop.Profile.Quadrature
