import LoopTimeRankPair
/-!
# Every nonzero combination has strictly positive reflected thermal norm at every separation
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Example
variable {d : ℕ}

def direction (z : Fin d × Fin d → ℂ) : Mat d := ∑ i, z i • history i

def twoCut (d n : ℕ) (X : Mat d) :=
  Matrix.trace (Xᴴ * (P d ^ (n+1) * X * P d ^ (n+1))) /
    Matrix.trace (P d ^ (2*n+1))

lemma direction_fixed (z : Fin d × Fin d → ℂ) (n : ℕ) :
    P d ^ (n+1) * direction z * P d ^ (n+1) = direction z := by
  simp only [direction,Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,fixed]

theorem stationary (z : Fin d × Fin d → ℂ) (n : ℕ) :
    twoCut d n (direction z) = Matrix.trace ((direction z)ᴴ * direction z) / (d:ℂ) := by
  rw [twoCut,direction_fixed,thermal]

theorem test_positive {z : Fin d × Fin d → ℂ} (p : 0 < d) (h : z ≠ 0) (n : ℕ) :
    0 < twoCut d n (direction z) := by
  rw [stationary]
  have a : direction z ≠ 0 := by
    intro g
    exact h (funext (Fintype.linearIndependent_iff.mp (independent d) z g))
  have b : Matrix.trace ((direction z)ᴴ * direction z) ≠ 0 :=
    mt trace_conjTranspose_mul_self_eq_zero_iff.mp a
  exact div_pos (lt_of_le_of_ne (posSemidef_conjTranspose_mul_self _).trace_nonneg (Ne.symm b))
    (by exact_mod_cast p)

end Example

#print axioms Example.direction_fixed
#print axioms Example.stationary
#print axioms Example.test_positive

end YMCS.Torus.WilsonLoop.Time
