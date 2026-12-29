import LoopAdaptive
/-!
# Fifth-power error for spatial loops of increasing perimeter
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate Matrix.Norms.L2Operator
namespace YMCS.Torus.WilsonLoop
open LatticePaths Vacuum
variable {N : Shape}

open YMCS.Marked.FiniteLevel.FiveBox
open SiteCut SiteCut.MomentCap LocalDet SiteCut.Near Vacuum.Forest Real

namespace Adaptive
variable {L : ℕ} {β D : ℝ} {k : ℤ}


lemma fifth {x t : ℝ} (a : 0 ≤ x) (b : 0 ≤ t) : x^4 * t ≤ x^5 + t^5 := by
  rcases le_total x t with q | q
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a q 4) b).trans ?_
    simpa only [← pow_succ] using (le_add_of_nonneg_left (pow_nonneg a 5) : t^4*t ≤ x^5 + t^4*t)
  refine (mul_le_mul_of_nonneg_left q (pow_nonneg a 4)).trans ?_
  rw [← pow_succ]
  exact le_add_of_nonneg_right (pow_nonneg b 5)

lemma fifth_cutoff (a : 0 < β) (b : 1 ≤ log β) :
    (L:ℝ)^4 * (2 * cutoff β L) ≤ 408 * (((L:ℝ)^5 + (log β)^5)/β) := by
  rw [cutoff,threshold,← add_div,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,
    div_le_div_iff_of_pos_right a]
  have e : extra L ≤ L + log β := by linarith only [upper L,b]
  have c := zero_le_one.trans b
  linarith only [mul_le_mul_of_nonneg_left e (by positivity : (0:ℝ) ≤ (L:ℝ)^4),
    fifth (Nat.cast_nonneg L) c,pow_nonneg c 5]

def errorAt (β : ℝ) (L : ℕ) :=
  408 * (((L:ℝ)^5 + (log β)^5)/β) + 24 * exp (-accuracy β)

theorem finite {l : ℕ} (C : Spatial N) (d : EvenBox N) (h : C.balanced) (p : Prices 1 D)
    (a : 1 < β) (lg : 1 ≤ log β) (m : β/2 ≤ margin β (l:ℤ))
    (b : accuracy β + need N β (l:ℤ) D ≤ margin β (l:ℤ) * threshold β)
    (s : 3 * exp (-(accuracy β)) ≤ 1/2) (z : residue (accuracy β) ≤ 1/2) :
    ‖expectation β l C.value - 1‖ ≤ errorAt β C.word.length := by
  have v := zero_lt_one.trans a
  have u : 0 < cutoff β C.word.length := add_pos_of_pos_of_nonneg (threshold_pos a)
    (div_nonneg (mul_nonneg (by norm_num) (positive _)) v.le)
  have g := C.cost.sub (Cost.scalar N 1)
  rw [norm_one] at g
  have y := response d p a.le ((by positivity : 0 ≤ β/2).trans m) (budget v m b) u
    (close z) g
  rw [← expectation_identity d a.le]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add
    ((C.regular_bound d h u).trans (fifth_cutoff v lg)) (y.trans (price s)))

lemma fifth_log : Tendsto (fun x : ℝ => (log x)^5 / x) atTop (𝓝 0) := by
  simpa only [Real.rpow_one,Real.rpow_natCast] using
    (isLittleO_log_rpow_rpow_atTop ((5:ℕ):ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero

end Adaptive

#print axioms Adaptive.fifth
#print axioms Adaptive.fifth_cutoff
#print axioms Adaptive.finite
#print axioms Adaptive.fifth_log

end YMCS.Torus.WilsonLoop
