import LoopStepWindExp
/-!
# Paired insertions and the cyclic anticommutator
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

def pair (T J : Mat I) (i k : ℕ) := (trace (J*T^i*J*T^k)).re

lemma swap (T J : Mat I) (i k : ℕ) : pair T J i k = pair T J k i := by
  unfold pair
  rw [Matrix.mul_assoc (J*T^i),trace_mul_comm,← Matrix.mul_assoc]

lemma cyclic (T J : Mat I) (i k r : ℕ) :
    (trace (T^i*J*T^k*J*T^r)).re = pair T J k (r+i) := by
  unfold pair
  rw [pow_add]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm (T^i)]
  simp only [Matrix.mul_assoc]

lemma anti (T J : Mat I) (i k : ℕ) :
    T^i*(T*J+J*T)*T^k=T^(i+1)*J*T^k+T^i*J*T^(k+1) := by
  rw [Matrix.mul_add,Matrix.add_mul,pow_succ T i,pow_succ' T k]
  simp only [Matrix.mul_assoc]

end Wind
end Step

#print axioms Step.Wind.swap
#print axioms Step.Wind.cyclic
#print axioms Step.Wind.anti

end YMCS.Torus.WilsonLoop.Time
