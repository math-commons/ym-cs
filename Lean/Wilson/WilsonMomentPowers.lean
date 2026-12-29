import WilsonMomentGram
/-!
# All interior moments lie on powers of one finite positive matrix
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}

variable [DecidableEq J] {A : Matrix J (Fin (n+1)) ℂ} {T : Mat J}

theorem Chain.reach (p : Chain F n T A) (m : ℕ) (i : Fin (n+1)) (hi : i.val=m)
    (r : J) : (T^m * A) r 0 = A r i := by
  induction m generalizing r i with
  | zero =>
    have e : i=0 := Fin.ext hi
    rw [pow_zero,Matrix.one_mul,e]
  | succ m ih =>
    let j : Fin (n+1) := ⟨m,by omega⟩
    rw [pow_succ',Matrix.mul_assoc,Matrix.mul_apply]
    simp_rw [ih j rfl]
    exact p.step j i hi.symm r

theorem Chain.gramPower (p : Chain F n T A) (i j : Fin (n+1)) :
    (Aᴴ * T^(i.val+j.val) * A) 0 0 = F (i.val+j.val) := by
  have ht : Tᴴ=T := p.pos.isHermitian
  have e : Aᴴ * T^(i.val+j.val) * A = (T^i.val*A)ᴴ * (T^j.val*A) := by
    rw [conjTranspose_mul,conjTranspose_pow,ht,pow_add]
    simp only [Matrix.mul_assoc]
  rw [e,← p.gram i j,Matrix.mul_apply,Matrix.mul_apply]
  simp only [conjTranspose_apply,p.reach _ i rfl,p.reach _ j rfl]

theorem Chain.power (p : Chain F n T A) (m : ℕ) (h : m ≤ 2*n) :
    (Aᴴ * T^m * A) 0 0 = F m := by
  let i : Fin (n+1) := ⟨m/2,by omega⟩
  let j : Fin (n+1) := ⟨m-m/2,by omega⟩
  have r := p.gramPower i j
  rwa [show i.val+j.val=m by dsimp [i,j]; omega] at r

#print axioms Chain.reach
#print axioms Chain.gramPower
#print axioms Chain.power
end YMCS.Torus.WilsonLoop.Profile.Quadrature
