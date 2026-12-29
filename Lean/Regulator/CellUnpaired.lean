import CellCopiesTurn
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

/-- A distinguished state with unchanged unit diagonal and rotation row. -/
structure Keeps [DecidableEq I] [DecidableEq J] (a : I) (b : J) (F : Mat I → Mat J) : Prop where
  sits : ∀ A : Mat I, A a a = 1 → F A b b = 1
  row : ∀ A : Mat I, (∀ i, A a i = if i = a then 1 else 0) →
    ∀ j, F A b j = if j = b then 1 else 0

theorem unpaired [DecidableEq I] (a : I) (r : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (b : J) (F : Mat I → Mat J),
      Amplifies (fun t => t^r) F ∧ Keeps a b F := by
  induction r with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,(),fun _ => 1,
      ⟨continuous_const,by simp,by simp,fun _ _ => PosSemidef.one,by simp⟩,?_,?_⟩
    · simp
    · simp
  | succ r ih =>
    obtain ⟨J,j,d,b,F,h,u,v⟩ := ih
    refine ⟨J × I,inferInstance,inferInstance,(b,a),fun A => F A ⊗ₖ A,
      ⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · apply continuous_matrix
      intro i k
      exact (h.smooth.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)
    · intro A B
      rw [h.send,mul_kronecker_mul]
    · intro A
      rw [h.adj,conjTranspose_kronecker]
    · intro A t
      exact (h.positive A t).kronecker t
    · intro A
      rw [trace_kronecker,h.read,pow_succ]
    · intro A t
      simp [u A t,t]
    · rintro A t ⟨i,k⟩
      simp only [kroneckerMap_apply,v A t,t,Prod.mk.injEq]
      split_ifs <;> simp_all

end Bridge

end
end YMCS.Torus
