import LoopTimeTransport
/-!
# Two continuous bounded coordinate charts for an arbitrarily thin diagonal strip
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

def clamp (x : ℝ) := max 0 (min 1 x)
def wrap (x : ℝ) := 12 * Int.fract ((x+6)/12) - 6
def partition (x : ℝ) := clamp ((4-|wrap x|)/2)
def saw (x : ℝ) := wrap x * clamp (6-|wrap x|) / 6

lemma range_clamp (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

lemma wrap_range (x : ℝ) : -6 ≤ wrap x ∧ wrap x < 6 := by
  have u := Int.fract_nonneg ((x+6)/12)
  have v := Int.fract_lt_one ((x+6)/12)
  unfold wrap
  constructor <;> linarith

lemma wrap_witness (x : ℝ) : ∃ m : ℤ, wrap x = x - 12*m := by
  refine ⟨⌊(x+6)/12⌋,?_⟩
  unfold wrap Int.fract
  ring

lemma wrap_eq {x : ℝ} {m : ℤ} (a : -6 ≤ x-12*m) (b : x-12*m < 6) :
    wrap x = x-12*m := by
  have u : 0 ≤ (x+6)/12-m ∧ (x+6)/12-m < 1 := by constructor <;> linarith
  rw [wrap,← Int.fract_sub_intCast _ m,Int.fract_eq_self.mpr u]
  ring

lemma wrap_second (x : ℝ) (h : 2 ≤ |wrap x|) : |wrap (x+6)| ≤ 4 := by
  obtain ⟨m,e⟩ := wrap_witness x
  obtain ⟨p,q⟩ := wrap_range x
  rcases le_abs.mp h with u|u
  · have s : wrap (x+6) = x+6-12*(↑(m+1:ℤ):ℝ) := by
      apply wrap_eq <;> push_cast <;> linarith
    rw [s,abs_le]
    push_cast
    constructor <;> linarith
  rw [wrap_eq (m:=m) (by linarith) (by linarith),abs_le]
  constructor <;> linarith

lemma wrap_cont {f : ℝ → ℝ} (a : Continuous f) (b : f (-6) = f 6) :
    Continuous (fun x => f (wrap x)) := by
  unfold wrap
  refine ContinuousOn.comp_fract (f:=fun _ : ℝ => fun t => f (12*t-6)) ?_
    (show Continuous (fun x : ℝ => (x+6)/12) by fun_prop) (fun _ => ?_)
  · exact (a.comp (show Continuous (fun x : ℝ × ℝ => 12*x.2-6) by fun_prop)).continuousOn
  norm_num
  exact b

lemma partition_cont : Continuous partition := by
  apply wrap_cont (f:=fun t => clamp ((4-|t|)/2))
  · unfold clamp
    fun_prop
  norm_num

lemma saw_cont : Continuous saw := by
  apply wrap_cont (f:=fun t => t * clamp (6-|t|) / 6)
  · unfold clamp
    fun_prop
  norm_num [clamp]

lemma saw_bound (x : ℝ) : |saw x| ≤ 1 := by
  obtain ⟨p,q⟩ := wrap_range x
  obtain ⟨a,b⟩ := range_clamp (6-|wrap x|)
  rw [saw,abs_div,abs_mul,abs_of_nonneg a,abs_of_pos (by norm_num : (0:ℝ) < 6)]
  have z := mul_le_of_le_one_right (abs_nonneg (wrap x)) b
  have y := abs_le.mpr ⟨p,q.le⟩
  linarith only [z,y]

lemma saw_eq {x : ℝ} (h : |wrap x| ≤ 5) : saw x = wrap x / 6 := by
  have a : 1 ≤ 6-|wrap x| := by linarith
  rw [saw,clamp,min_eq_left a,max_eq_right zero_le_one,mul_one]

lemma saw_local {x y : ℝ} (h : |x-y| ≤ 1) (p : |wrap x| ≤ 4) :
    saw x - saw y = (x-y)/6 := by
  obtain ⟨m,e⟩ := wrap_witness x
  obtain ⟨a,b⟩ := abs_le.mp p
  obtain ⟨c,d⟩ := abs_le.mp h
  have u : wrap y = y-12*m := wrap_eq (by linarith) (by linarith)
  have v : |wrap y| ≤ 5 := abs_le.mpr (by constructor <;> linarith)
  rw [saw_eq (by linarith only [p] : |wrap x| ≤ 5),saw_eq v,e,u]
  ring

end Ribbon

#print axioms Ribbon.range_clamp
#print axioms Ribbon.wrap_range
#print axioms Ribbon.wrap_witness
#print axioms Ribbon.wrap_eq
#print axioms Ribbon.wrap_second
#print axioms Ribbon.wrap_cont
#print axioms Ribbon.partition_cont
#print axioms Ribbon.saw_cont
#print axioms Ribbon.saw_bound
#print axioms Ribbon.saw_eq
#print axioms Ribbon.saw_local

end YMCS.Torus.WilsonLoop.Time
