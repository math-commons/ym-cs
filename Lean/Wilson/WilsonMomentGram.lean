import WilsonCompression
/-!
# Extended Hankel positivity supplies an exact finite positive propagator
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature
variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

variable {n : ℕ} {F : ℕ → ℝ}

def hankel (F : ℕ → ℝ) (s n : ℕ) : Mat (Fin n) :=
  of fun i j => (F (i.val+j.val+s) : ℂ)

structure Good (F : ℕ → ℝ) (n : ℕ) : Prop where
  straight : (hankel F 0 (n+2)).PosSemidef
  shifted : (hankel F 1 (n+1)).PosSemidef

structure Chain (F : ℕ → ℝ) (n : ℕ) (T : Mat J) (A : Matrix J (Fin (n+1)) ℂ) : Prop where
  pos : T.PosSemidef
  gram (i j : Fin (n+1)) : (Aᴴ*A) i j = F (i.val+j.val)
  step (i j : Fin (n+1)) : i.val+1=j.val → ∀ r, (T*A) r i = A r j

theorem Good.chain (g : Good F n) :
    ∃ (T : Mat (Fin (n+2))) (A : Matrix (Fin (n+2)) (Fin (n+1)) ℂ), Chain F n T A := by
  let X := CFC.sqrt (hankel F 0 (n+2))
  have y : Xᴴ = X := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have gram : Xᴴ * X = hankel F 0 (n+2) := by
    rw [y]
    exact CFC.sqrt_mul_sqrt_self _ g.straight.nonneg
  let A := X.submatrix id Fin.castSucc
  let B : Matrix (Fin (n+2)) (Fin (n+1)) ℂ := X.submatrix id Fin.succ
  have val (i j : Fin (n+1)) : (Aᴴ*A) i j = F (i.val+j.val) := by
    have s := congrFun (congrFun gram i.castSucc) j.castSucc
    simpa only [mul_apply,conjTranspose_apply,submatrix_apply,A,id_eq,hankel,of_apply,
      Fin.val_castSucc,Nat.add_zero] using s
  have lag : hankel F 1 (n+1) = Bᴴ*A := by
    ext i j
    have s := congrFun (congrFun gram i.succ) j.castSucc
    simpa only [mul_apply,conjTranspose_apply,submatrix_apply,A,B,id_eq,hankel,of_apply,
      Fin.val_castSucc,Fin.val_succ,Nat.add_zero,add_right_comm i.val 1] using s.symm
  obtain ⟨T,p,_,e⟩ := Quadrature.shifted lag g.shifted
  refine ⟨T,A,p,val,?_⟩
  intro i j h
  apply e i j
  intro k
  rw [val,hankel,of_apply,← h,add_assoc]

#print axioms hankel
#print axioms Good
#print axioms Chain
#print axioms Good.chain
end YMCS.Torus.WilsonLoop.Profile.Quadrature
