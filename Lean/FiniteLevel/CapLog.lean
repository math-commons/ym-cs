import CapCriterion
/-!
# The relative estimate also controls the real logarithms used in the box tests
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

open LocalDet Near Vacuum.Forest

def logCapped (N : Shape) (β : ℝ) (k : ℤ) (a : ℝ → ℝ) :=
  log (capped N β k a).re

lemma value_re (N : Shape) {β : ℝ} (b : 0 ≤ β) (k : ℤ) (a : ℝ → ℝ) :
    (value N β k a).re = (capped N β k a).re / (Z N β k).re := by
  unfold value
  conv_lhs => rw [(strict_trace N b k).1]
  rw [Complex.div_ofReal_re]

lemma log_difference {N : Shape} {β : ℝ} {k : ℤ} {a : ℝ → ℝ}
    (b : 0 ≤ β) (t : 0 < (value N β k a).re) :
    logCapped N β k a - log (Z N β k).re = log (value N β k a).re := by
  have q := (strict_trace N b k).2
  rw [value_re N b k a] at t ⊢
  rw [logCapped, Real.log_div (show 0 < (capped N β k a).re by simpa only [zero_mul] using (lt_div_iff₀ q).mp t).ne' q.ne']

lemma approach_log {W : ℕ → Shape} {β : ℕ → ℝ} {k : ℤ} {a : ℕ → ℝ → ℝ}
    (b : Tendsto β atTop atTop)
    (h : Tendsto (fun j => value (W j) (β j) k (a j)) atTop (𝓝 1)) :
    Tendsto (fun j => logCapped (W j) (β j) k (a j) - log (Z (W j) (β j) k).re)
      atTop (𝓝 0) := by
  have w : Tendsto (fun j => (value (W j) (β j) k (a j)).re) atTop (𝓝 1) :=
    (Complex.continuous_re.tendsto _).comp h
  have y := (Real.continuousAt_log one_ne_zero).tendsto.comp w
  rw [Real.log_one] at y
  refine y.congr' ?_
  filter_upwards [b.eventually (eventually_ge_atTop 0),w.eventually (lt_mem_nhds zero_lt_one)]
    with i v u
  exact (log_difference v u).symm

end SiteCut

#print axioms SiteCut.value_re
#print axioms SiteCut.log_difference
#print axioms SiteCut.approach_log

end FiveBox
end YMCS.Marked.FiniteLevel
