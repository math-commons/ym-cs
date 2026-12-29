import LoopTimeChargeFloor
/-!
# Unpaired fermion powers retain a two-unit cost per determinant
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open scoped Kronecker
variable [DecidableEq I]

theorem copies (q : I → ℝ) (p : ∀ i, -2 ≤ q i) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (F : Mat I → Mat J) (w : J → ℝ),
      Amplifies (fun t => t^k) F ∧ (∀ j, -(2*k:ℝ) ≤ w j) ∧
      ∀ z, F (energy q z) = energy w z := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ => 1,fun _ => 0,
      ⟨continuous_const,by simp,by simp,fun _ _ => PosSemidef.one,by simp⟩,
      by simp,by simp [energy]⟩
  | succ k ih =>
    obtain ⟨J,j,d,F,w,h,b,a⟩ := ih
    refine ⟨J × I,inferInstance,inferInstance,fun A => F A ⊗ₖ A,
      fun i => w i.1 + q i.2,⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
    · apply continuous_matrix
      intro _ _
      exact (h.smooth.matrix_elem _ _).mul (continuous_id.matrix_elem _ _)
    · intro A B
      rw [h.send,mul_kronecker_mul]
    · intro A
      rw [h.adj,conjTranspose_kronecker]
    · intro A t
      exact (h.positive A t).kronecker t
    · intro A
      rw [trace_kronecker,h.read,pow_succ]
    · intro i
      push_cast
      linarith [b i.1,p i.2]
    · intro z
      dsimp only
      rw [a,energy,energy,diagonal_kronecker_diagonal]
      simp only [energy,Complex.ofReal_add,add_mul,Complex.exp_add]

end Charge

#print axioms Charge.copies

end YMCS.Torus.WilsonLoop.Time
