import LoopStepBundleOrdered
/-!
# Geometric propagation of the two-slot concentration estimate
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

namespace Near

variable {η ρ : ℝ}

theorem weighted_geom (p : 0 ≤ η) (_q : 2 * η < 1) (_r : 0 ≤ ρ)
    (w : 4 * ρ ≤ 1 - 2 * η) (n : ℕ) :
    ρ * ∑ i ∈ range n, (2 * η)^i ≤ 1/4 := by
  have h : (∑ i ∈ range n, (2*η)^i)*(1-2*η) = 1 - (2*η)^n := by
    rw [mul_sub,mul_one]
    have f := geom_sum_mul (2*η) n
    rw [mul_sub,mul_one] at f
    linarith
  have g := mul_le_mul_of_nonneg_right w (show 0 ≤ ∑ i ∈ range n, (2*η)^i by positivity)
  have d : 0 ≤ (2*η)^n := by positivity
  linarith only [g,h,d]

theorem upper_tail (p : 0 ≤ η) (q : 2 * η < 1) (r : 0 ≤ ρ)
    (w : 4 * ρ ≤ 1 - 2 * η) (n u : ℕ) (T : ℕ → ℝ)
    {ε : ℝ} (e : 0 ≤ ε) (h : ∀ v, u < v → T v ≤ ε*2^v) :
    ρ * ∑ i ∈ range n, η^i*T (u+1+i) ≤ ε*2^u/2 := by
  have a := weighted_geom p q r w n
  have b : ∑ i ∈ range n, η^i*T (u+1+i) ≤
      (ε*2^u*2) * ∑ i ∈ range n, (2*η)^i := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun i _ => ?_
    refine (mul_le_mul_of_nonneg_left (h (u+1+i) (by omega)) (by positivity : 0 ≤ η^i)).trans_eq ?_
    rw [pow_add,pow_succ,mul_pow]
    ring
  refine (mul_le_mul_of_nonneg_left b r).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ ε*2^u*2)).trans_eq (by ring)

end Near
end Step

#print axioms Step.Near.weighted_geom
#print axioms Step.Near.upper_tail

end YMCS.Torus.WilsonLoop.Time
