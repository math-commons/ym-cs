import LoopStepSpinCov
/-!
# A lower bound for the mean pair by the square of the triplet fraction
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

lemma shift (T Q : Mat I) (q : ℝ) (i k : ℕ) :
    pair T (Q-q • 1) i k =
      pair T Q i k - 2*q*(trace (Q*T^(i+k))).re + q^2*(trace (T^(i+k))).re := by
  have c : trace (T^i*Q*T^k) = trace (Q*T^(i+k)) := by
    rw [Matrix.mul_assoc,trace_mul_comm (T^i)]
    rw [Matrix.mul_assoc,← pow_add,Nat.add_comm k i]
  unfold pair
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.one_mul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul,c]
  rw [pow_add]
  simp only [Matrix.mul_assoc]
  ring

theorem centered (t : Tᴴ = T) (s : Qᴴ = Q) (n : ℕ) (q : ℝ)
    (h : (trace (Q*T^(2*n))).re = q*(trace (T^(2*n))).re) :
    (2*n:ℝ)*q^2*(trace (T^(2*n))).re ≤ ∑ i ∈ range (2*n), pair T Q i (2*n-i) := by
  have a : (Q-q • 1)ᴴ = Q-q • 1 := by simp [s]
  have d (i : ℕ) (v : i∈range (2*n)) :
      pair T (Q-q • 1) i (2*n-i) = pair T Q i (2*n-i) - q^2*(trace (T^(2*n))).re := by
    rw [shift, Nat.add_sub_of_le (mem_range.mp v).le,h]
    ring
  have r := covariance t a n
  rw [sum_congr rfl d,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at r
  push_cast at r
  linarith only [r]

end Wind
end Step

#print axioms Step.Wind.shift
#print axioms Step.Wind.centered

end YMCS.Torus.WilsonLoop.Time
