import LoopStepSpinPair
/-!
# Nonnegative quadratic forms at neighboring gaps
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

lemma combine (t : Tᴴ = T) (s : Jᴴ = J) (i k p q : ℕ) :
    (trace ((T^i*J*T^k)ᴴ*(T^p*J*T^q))).re = pair T J (i+p) (q+k) := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_pow,
    conjTranspose_pow,t,s]
  convert cyclic T J k (i+p) q using 3
  rw [pow_add]
  simp only [Matrix.mul_assoc]

lemma square (t : Tᴴ = T) (s : Jᴴ = J) (i k : ℕ) :
    0 ≤ pair T J (2*i+2) (2*k) + 2 * pair T J (2*i+1) (2*k+1) +
        pair T J (2*i) (2*k+2) := by
  let V := T^i*(T*J+J*T)*T^k
  have h : 0 ≤ (trace (Vᴴ*V)).re := by rw [column]; positivity
  unfold V at h
  rw [anti,conjTranspose_add,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,
    trace_add,trace_add,trace_add,Complex.add_re,Complex.add_re,Complex.add_re,
    combine t s,combine t s,combine t s,combine t s] at h
  rw [show i+1+(i+1)=2*i+2 by omega,show i+1+i=2*i+1 by omega,
    show i+(i+1)=2*i+1 by omega,show i+i=2*i by omega,show k+k=2*k by omega,
    show k+1+k=2*k+1 by omega, show k+(k+1)=2*k+1 by omega,
    show k+1+(k+1)=2*k+2 by omega] at h
  linarith

end Wind
end Step

#print axioms Step.Wind.combine
#print axioms Step.Wind.square

end YMCS.Torus.WilsonLoop.Time
