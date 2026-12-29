import LoopStepSpinSquare
/-!
# Cyclic pair covariance without assuming a positive transfer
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

namespace Step
open Reference Vacuum.Forest

namespace Wind
open Interlace
open WilsonSlice (Mat)
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {I : Type} [Fintype I] [DecidableEq I]
variable {T J Q : Mat I} {n m : ℕ}

lemma close_pairs (f : ℕ → ℝ) (h : f 0=f (2*n))
    (p : ∀ i, i<n → 0 ≤ f (2*i)+2*f (2*i+1)+f (2*i+2)) :
    0 ≤ ∑ i ∈ range (2*n), f i := by
  have g (j) (d : j ≤ n) :
      f 0-f (2*j) ≤ 2*∑ i ∈ range (2*j), f i := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,sum_range_succ,sum_range_succ]
      linarith only [ih (by omega),p j d]
  have w := g n le_rfl
  rw [h] at w
  linarith

theorem covariance (t : Tᴴ = T) (s : Jᴴ = J) (n : ℕ) :
    0 ≤ ∑ i ∈ range (2*n), pair T J i (2*n-i) := by
  refine close_pairs (fun i => pair T J i (2*n-i)) ?_ ?_
  · simpa using swap T J 0 (2*n)
  intro i p
  have w := square t s i (n-i-1)
  rw [show 2*(n-i-1)=2*n-(2*i+2) by omega,
    show 2*n-(2*i+2)+1=2*n-(2*i+1) by omega,
    show 2*n-(2*i+2)+2=2*n-2*i by omega] at w
  linarith

end Wind
end Step

#print axioms Step.Wind.close_pairs
#print axioms Step.Wind.covariance

end YMCS.Torus.WilsonLoop.Time
