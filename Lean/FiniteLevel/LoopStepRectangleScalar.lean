import BeamTable
import RefPositive
/-!
# A spacing comparison for the eigenvalue factors of an even rectangle difference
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

namespace Creutz
variable {u v : ℝ}

/-- Two-sided comparison, including equal and zero transfer eigenvalues. -/
lemma pair_odd (p : 0 ≤ u) (w : 0 ≤ v) (q : ℕ) :
    (2*(q:ℝ)+1) * (u*v)^q * (u-v)^2 ≤ (u-v)*(u^(2*q+1)-v^(2*q+1)) := by
  induction q with
  | zero => simp [sq]
  | succ q ih =>
    have a := mul_le_mul_of_nonneg_left ih (mul_nonneg p w)
    have b := mul_nonneg (sq_nonneg (u^(q+1)-v^(q+1))) (sq_nonneg (u-v))
    push_cast
    rw [show 2*(q+1)+1 = 2*q+1+2 by omega, pow_add u _ 2,pow_add v _ 2,
        pow_succ (u*v)]
    simp only [pow_succ, mul_pow, pow_mul,pow_zero,one_mul] at *
    linarith only [a,b]

theorem pair_even (p : 0 ≤ u) (w : 0 ≤ v) (q : ℕ) :
    ((q:ℝ)+1)^2 * (u*v)^q * (u-v)^2 ≤ (u^(q+1)-v^(q+1))^2 := by
  induction q with
  | zero => simp
  | succ q ih =>
    have a := mul_le_mul_of_nonneg_left ih (mul_nonneg p w)
    have b := pair_odd p w (q+1)
    push_cast at *
    rw [show 2*(q+1)+1 = (q+1)*2+1 by omega,pow_succ u ((q+1)*2),
      pow_succ v ((q+1)*2),pow_mul,pow_mul] at b
    rw [pow_succ (u*v)] at b
    rw [pow_succ (u*v),pow_succ u (q+1),pow_succ v (q+1)]
    linarith only [a,b]

end Creutz

end Step

#print axioms Step.Creutz.pair_odd
#print axioms Step.Creutz.pair_even

end YMCS.Torus.WilsonLoop.Time
