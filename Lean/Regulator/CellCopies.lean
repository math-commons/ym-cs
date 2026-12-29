import CellSector
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Bridge
open scoped ComplexOrder MatrixOrder
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]

open WilsonSlice TimeCycle
open scoped Kronecker

structure Amplifies (φ : ℂ → ℂ) (F : Mat I → Mat J) : Prop where
  smooth : Continuous F
  send : ∀ A B, F (A*B) = F A * F B
  adj : ∀ A, F Aᴴ = (F A)ᴴ
  positive : ∀ A, A.PosSemidef → (F A).PosSemidef
  read : ∀ A, trace (F A) = φ A.trace

abbrev Copies (r : ℕ) (F : Mat I → Mat J) :=
  Amplifies (fun t => (↑(‖t‖^2) : ℂ)^r) F

def pair (A : Mat I) : Mat (I × I) := A ⊗ₖ (Aᴴ)ᵀ

theorem pair_data : Copies 1 (pair (I := I)) where
  smooth := by
    apply continuous_matrix
    intro i j
    exact (continuous_id.matrix_elem _ _).mul
      (continuous_id.matrix_conjTranspose.matrix_transpose.matrix_elem _ _)
  send A B := by rw [pair,conjTranspose_mul,transpose_mul,mul_kronecker_mul]; rfl
  adj A := by
    have q : ((Aᴴ)ᵀ)ᴴ = Aᵀ := by
      ext i j
      simp
    rw [pair,pair,conjTranspose_kronecker,conjTranspose_conjTranspose,q]
  positive A a := by
    unfold pair
    rw [a.isHermitian.eq]
    exact a.kronecker a.transpose
  read A := by
    rw [pair,trace_kronecker,trace_transpose,trace_conjTranspose,Complex.star_def,Complex.mul_conj,
      Complex.normSq_eq_norm_sq, pow_one]

theorem copies (I : Type) [Fintype I] (r : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (F : Mat I → Mat J), Copies r F := by
  induction r with
  | zero =>
    refine ⟨Unit,inferInstance,fun _ => 1,continuous_const,by simp,by simp,
      fun _ _ => PosSemidef.one,?_⟩
    simp
  | succ r ih =>
    obtain ⟨J,j,F,h⟩ := ih
    refine ⟨J × I × I,inferInstance,fun A => F A ⊗ₖ pair A,?_,?_,?_,?_,?_⟩
    · apply continuous_matrix
      intro i j
      exact (h.smooth.matrix_elem _ _).mul (pair_data.smooth.matrix_elem _ _)
    · intro A B
      rw [h.send,pair_data.send,mul_kronecker_mul]
    · intro A
      rw [h.adj,pair_data.adj,conjTranspose_kronecker]
    · intro A a
      exact (h.positive A a).kronecker (pair_data.positive A a)
    · intro A
      rw [trace_kronecker,h.read,pair_data.read,pow_one,pow_succ _ r]

end Bridge

end
end YMCS.Torus
