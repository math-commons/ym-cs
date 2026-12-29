import LoopTimeCharts
/-!
# Separating the squared trace difference on a diagonal strip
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

namespace Ribbon
open MomentCap
variable {β r : ℝ} {k : ℤ}

lemma partition_bound (x : ℝ) : 0 ≤ partition x ∧ partition x ≤ 1 := range_clamp _

lemma partition_off {x : ℝ} (h : 4 ≤ |wrap x|) : partition x = 0 :=
  max_eq_left ((min_le_right _ _).trans (show (4-|wrap x|)/2 ≤ 0 by linarith))

lemma partition_on {x : ℝ} (h : |wrap x| ≤ 2) : partition x = 1 := by
  have e : 1 ≤ (4-|wrap x|)/2 := by linarith
  rw [partition,clamp,min_eq_left e,max_eq_right zero_le_one]

lemma separate {x y : ℝ} (h : |x-y| ≤ 1) :
    partition x * (saw x - saw y)^2 + (1-partition x) * (saw (x+6) - saw (y+6))^2 =
      ((x-y)/6)^2 := by
  have a : partition x * (saw x - saw y)^2 = partition x * ((x-y)/6)^2 := by
    rcases le_total |wrap x| 4 with g|g
    · rw [saw_local h g]
    rw [partition_off g,zero_mul,zero_mul]
  rw [a]
  rcases le_total |wrap x| 2 with g|g
  · rw [partition_on g,sub_self,zero_mul,one_mul,add_zero]
  have e : |x+6-(y+6)| ≤ 1 := by rwa [add_sub_add_right_eq_sub]
  rw [saw_local e (wrap_second x g),add_sub_add_right_eq_sub]
  ring

lemma recover {d x y : ℝ} (p : 0 < d) (h : |x-y| ≤ d) :
    (x-y)^2 = (6*d)^2 *
      (partition (x/d) * (saw (x/d) - saw (y/d))^2 +
        (1-partition (x/d)) * (saw (x/d+6) - saw (y/d+6))^2) := by
  have q : |x/d-y/d| ≤ 1 := by
    rw [← sub_div,abs_div,abs_of_pos p,div_le_one p]
    exact h
  rw [separate q,← mul_pow]
  congr 1
  field_simp

def gate (d : ℝ) (b : Bool) (x : ℝ) :=
  if b then 1-partition (x/d) else partition (x/d)

def chart (d : ℝ) (b : Bool) (x : ℝ) := saw (x/d + if b then 6 else 0)

lemma gate_cont (d : ℝ) (b : Bool) : Continuous (gate d b) := by
  cases b
  · exact partition_cont.comp (continuous_id.div_const d)
  exact continuous_const.sub (partition_cont.comp (continuous_id.div_const d))

lemma gate_bound (d : ℝ) (b : Bool) (x : ℝ) : |gate d b x| ≤ 1 := by
  obtain ⟨p,q⟩ := partition_bound (x/d)
  unfold gate
  split <;> rw [abs_le] <;> constructor <;> linarith

lemma chart_cont (d : ℝ) (b : Bool) : Continuous (chart d b) :=
  saw_cont.comp ((continuous_id.div_const d).add continuous_const)

end Ribbon

#print axioms Ribbon.partition_bound
#print axioms Ribbon.partition_off
#print axioms Ribbon.partition_on
#print axioms Ribbon.separate
#print axioms Ribbon.recover
#print axioms Ribbon.gate_cont
#print axioms Ribbon.gate_bound
#print axioms Ribbon.chart_cont

end YMCS.Torus.WilsonLoop.Time
