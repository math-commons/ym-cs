import PulseBand
/-!
# The two color occupations bound both ends of the spectral interval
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


variable {S : Type} [DecidableEq S] [Fintype S]
lemma spectrum (x : S) (s : Space (Color × S)) : |modes (placed x) s| ≤ (2:ℝ) := by
  refine abs_le.mpr ⟨occupancy x s,?_⟩
  let u : Color × S ⊕ Color × S := Sum.inl (1,x)
  let v : Color × S ⊕ Color × S := Sum.inr (1,x)
  let f (a : Color × S ⊕ Color × S) (i : Color × S ⊕ Color × S) : ℝ :=
    if i = a then 1 else 0
  have h (a : Color × S ⊕ Color × S) : ∑ i ∈ s.2.val, f a i ≤ (1:ℝ) := by
    simp only [f,sum_ite_eq']
    split <;> norm_num
  have p : ∀ i, both (placed x) i ≤ f u i + f v i := by
    rintro (⟨i,y⟩|⟨i,y⟩) <;> by_cases e : y = x <;> fin_cases i <;>
      norm_num [placed,tone,f,u,v,both,e] <;> split <;> norm_num
  refine le_trans (sum_le_sum (fun i _ => p i)) ?_
  rw [sum_add_distrib]
  linarith [h u,h v]

open scoped Kronecker
variable [DecidableEq I]

theorem tensor (q : I → ℝ) (p : ∀ i, |q i| ≤ 2) (k : ℕ) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (F : Mat I → Mat J) (w : J → ℝ),
      Amplifies (fun t => t^k) F ∧ (∀ j, |w j| ≤ (2*k:ℝ)) ∧
      ∀ z, F (Charge.energy q z) = Charge.energy w z := by
  induction k with
  | zero =>
    refine ⟨Unit,inferInstance,inferInstance,fun _ => 1,fun _ => 0,
      ⟨continuous_const,by simp,by simp,fun _ _ => PosSemidef.one,by simp⟩,
      by simp,by simp [Charge.energy]⟩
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
      exact (abs_add_le _ _).trans (by linarith [b i.1,p i.2])
    · intro z
      dsimp only
      rw [a,Charge.energy,Charge.energy,diagonal_kronecker_diagonal]
      simp only [Charge.energy,Complex.ofReal_add,add_mul,Complex.exp_add]

#print axioms spectrum
#print axioms tensor

end Pulse
end YMCS.Torus.WilsonLoop.Time
