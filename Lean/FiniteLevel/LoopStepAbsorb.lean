import LoopStepPrice
/-!
# Five-to-one exponential absorption under a moving denominator floor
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

lemma absorb {A u : ℝ} (h : 0 < u) (p : u ≤ 1/14) (q : u ≤ A) :
    u^5 ≤ A/2 ∧ 14*u^5/A^3 ≤ u := by
  have a := h.trans_le q
  have d : u ≤ 1 := by linarith
  constructor
  · have t : u^4 ≤ 1/14 := (pow_le_of_le_one h.le d (by decide : (4:ℕ) ≠ 0)).trans p
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right t h.le]
  rw [div_le_iff₀ (by positivity)]
  have t := pow_le_pow_left₀ h.le q 3
  have z := mul_le_mul_of_nonneg_right
    (show 14*u ≤ 1 by linarith) (show 0 ≤ u^4 by positivity)
  linarith only [z,mul_le_mul_of_nonneg_left t h.le]

lemma exp_absorb {A ε t : ℝ} (h : Real.exp (-(ε/5)*t) ≤ A)
    (k : Real.exp (-(ε/5)*t) ≤ 1/14) :
    Real.exp (-ε*t) ≤ A/2 ∧
      14*Real.exp (-ε*t)/A^3 ≤ Real.exp (-(ε/5)*t) := by
  have p := absorb (Real.exp_pos _) k h
  rwa [← Real.exp_nat_mul,show (↑(5:ℕ):ℝ)*(-(ε/5)*t) = -ε*t by push_cast; ring] at p

end Step

#print axioms Step.absorb
#print axioms Step.exp_absorb

end YMCS.Torus.WilsonLoop.Time
