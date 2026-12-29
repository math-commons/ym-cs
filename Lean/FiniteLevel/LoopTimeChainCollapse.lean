import LoopTimeChainParity
/-!
# All positive physical delays are independent of lattice clocks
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

def extra {s t : Delay u} (p : s.date = t.date) : Delay u where
  tick i := max 0 (t.tick i - s.tick i)
  date := 0
  nonneg := Eventually.of_forall fun i => le_max_left _ _
  limit := by
    have h := (t.limit.sub s.limit).max (tendsto_const_nhds (x:=(0:ℝ)))
    rw [p,sub_self,max_self] at h
    refine h.congr fun i => ?_
    rw [Int.cast_max,Int.cast_zero,Int.cast_sub,mul_max_of_nonneg _ _ i.2.pos.le,mul_zero,
      mul_sub,max_comm]

end Delay


variable {R : Kernel l u C} {ω : Chain u → E}

namespace System
variable (A : System R ω)
include A


variable (e : (u : Filter Index) ≤ tower) (a : Law l μ u C Q₀ S)
include e a

lemma no_flip (s : Delay u) (x : Chain u) (h : A.T s (A.T s (ω x)) = ω x) :
    A.T s (ω x) = ω x := by
  have b := midpoint (positivity e a R s ![x,push s x])
  change 2 * (R.val x (push s (push s x))).re ≤
    (R.val x (push s x)).re + (R.val (push s x) (push s (push s x))).re at b
  simp only [← A.inner,← A.shift,h] at b
  have k := congrArg Complex.re (inner_conj_symm (𝕜:=ℂ) (ω x) (A.T s (ω x)))
  simp only [Complex.conj_re] at k
  have d := pow_le_pow_left₀ (norm_nonneg _) (A.time_norm s (ω x)) 2
  have r : ‖A.T s (ω x) - ω x‖^2 = 0 := by
    apply le_antisymm _ (sq_nonneg _)
    rw [norm_sub_sq (𝕜:=ℂ),RCLike.re_to_complex]
    rw [← RCLike.re_to_complex,inner_self_eq_norm_sq] at b
    linarith only [d,b,k]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp r))

variable [CompleteSpace E]

lemma null_absorbed {s t : Delay u} (p : s.date = 0) (q : 0 < t.date) :
    A.T (s.add t) = A.T t := by
  rw [A.time_add]
  apply ContinuousLinearMap.ext_on A.total
  rintro _ ⟨x,rfl⟩
  have k := A.fixed_two p q (ω x)
  rw [A.shift t] at k
  change A.T s (A.T t _) = _
  rw [A.shift t]
  exact A.no_flip e a _ _ k

theorem same_time {s t : Delay u} (p : s.date = t.date) (q : 0 < t.date) :
    A.T s = A.T t := by
  rw [← A.null_absorbed e a (s:=Delay.extra p) rfl (p.trans_gt q),
    ← A.null_absorbed e a (s:=Delay.extra p.symm) rfl q]
  apply A.agree
  exact Eventually.of_forall fun i => by simp only [Delay.add,Delay.extra]; omega

end System

end Chains
end Mixed

#print axioms Mixed.Chains.Delay.extra
#print axioms Mixed.Chains.System.no_flip
#print axioms Mixed.Chains.System.null_absorbed
#print axioms Mixed.Chains.System.same_time

end YMCS.Torus.WilsonLoop.Time
