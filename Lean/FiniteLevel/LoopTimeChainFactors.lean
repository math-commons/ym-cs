import LoopTimeChainSystem
/-!
# Any positive delay absorbs arbitrarily many infinitesimal steps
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

namespace Mixed
open Bath
open InfiniteBox (StateWord Plan Coordinates entry lattice doubled)
open ThermalBound (Scalar)
variable {C : Family} {l : ℕ} {μ : ℝ} {u : Ultrafilter Index} {Q₀ : ProbabilityMeasure TraceBox}

namespace Chains
open Corridor

namespace Delay

def times (z : Delay u) (n : ℕ) : Delay u where
  tick i := (n:ℤ) * z.tick i
  date := (n:ℝ≥0) * z.date
  nonneg := z.nonneg.mono fun _ h => mul_nonneg (by positivity) h
  limit := by
    refine (z.limit.const_mul (n:ℝ)).congr ?_
    intro i
    simp only [Int.cast_mul,Int.cast_natCast]
    ring

lemma eventual_le {s t : Delay u} (p : s.date < t.date) :
    ∀ᶠ i in (u : Filter Index), s.tick i ≤ t.tick i := by
  filter_upwards [s.limit.eventually_lt t.limit (NNReal.coe_lt_coe.mpr p)] with i h
  exact_mod_cast ((mul_lt_mul_iff_right₀ i.2.pos).mp h).le

def leftover (s t : Delay u) (p : s.date < t.date) : Delay u where
  tick i := t.tick i - s.tick i
  date := t.date - s.date
  nonneg := (eventual_le p).mono fun _ d => sub_nonneg.mpr d
  limit := by
    simpa only [Int.cast_sub,mul_sub,NNReal.coe_sub p.le] using t.limit.sub s.limit

end Delay

variable {R : Kernel l u C} {ω : Chain u → E}

namespace System
variable (A : System R ω)
include A

lemma at_zero {s : Delay u} (p : ∀ᶠ i in (u : Filter Index), s.tick i = 0) :
    A.T s = 1 := by
  apply ContinuousLinearMap.ext_on A.total
  rintro _ ⟨x,rfl⟩
  rw [A.shift]
  refine A.toRealized.coincide ?_
  filter_upwards [p] with i h
  simp only [push,Chain.shift_fn,h,tr_zero]

lemma power (s : Delay u) (n : ℕ) : A.T (s.times n) = A.T s ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact A.at_zero (Eventually.of_forall fun i => by simp [Delay.times])
  | succ n h =>
    rw [pow_succ,← h,← A.time_add]
    apply A.agree
    exact Eventually.of_forall fun i => by simp [Delay.times,Delay.add,add_mul]

lemma factor {s t : Delay u} (p : s.date = 0) (q : 0 < t.date) (n : ℕ) :
    ∃ d, A.T t = A.T s ^ n * A.T d := by
  have h : (s.times n).date < t.date := by simp [Delay.times,p,q]
  refine ⟨(s.times n).leftover t h,?_⟩
  rw [← A.power,← A.time_add]
  apply A.agree
  exact Eventually.of_forall fun i => by simp only [Delay.leftover,Delay.add]; omega

end System

end Chains
end Mixed

#print axioms Mixed.Chains.Delay.times
#print axioms Mixed.Chains.Delay.eventual_le
#print axioms Mixed.Chains.Delay.leftover
#print axioms Mixed.Chains.System.at_zero
#print axioms Mixed.Chains.System.power
#print axioms Mixed.Chains.System.factor

end YMCS.Torus.WilsonLoop.Time
