import ParityMarkJoint
import ParityFirstMatch
/-!
# The first interacting increment in the original physical units

The two locations survive selection of the source and resolution.
The coupling, the Wilson action and the signed law also belong to
this same step.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open PairStep.Inherited YMCS.Curvature YMCS.Curvature.Scales Bare
variable (S : LadderScheme l τ 1) (m : ℕ+) (j : ℕ) (hL : 0 < L)

def highValue {s : PairStep 1} (v : FirstRows s) :=
  (s.β * (gap j:ℝ)^3)^2 * highCumulant v s.q (labels diagonal shear)

theorem initial_high (hl : 2 ≤ l.val) (hg : 0 < g) (a : onGrid S m j hL g) :
    ∃ s : PairStep 1, started S (clusterSample m j hL g) (meshRatio l j) s ∧
      geometry (τ:=τ) m j hL g s ∧
      meshRatio l j = running (L:=L) m g * s.output ∧
      ∃ v : FirstRows s, v.Shared ∧ quarticAndDrift v = 0 ∧
        |highValue j v| ≤ initialPrice S (running (L:=L) m g) (meshRatio l j) 1 ∧
        |s.value.im - highValue j v| ≤
          initialPrice S (running (L:=L) m g) (meshRatio l j) 2 := by
  obtain ⟨s,u,h,k,d⟩ := start_physical S m j hL hl hg a
  obtain ⟨v,c⟩ := h.resolve (Bare.emptyCarry s 1 zero_lt_one)
  obtain ⟨T,w,_,err⟩ := initial_wilson S u d v
  have z := Flow.pair_zero v c
  have f := weighted_high T v u.2.1 k.2.2.2.2.2
  have norm : distance L (fraction m) / (grid m j hL).a = gap j := by
    have e := ratio m j hL l
    rw [meshRatio,← div_div] at e
    exact (div_left_inj' (by positivity : (l.val:ℝ) ≠ 0)).mp e
  rw [Bare.multiplier,norm,← k.2.1] at f
  rw [z,add_zero,f] at err
  rw [f] at w
  exact ⟨s,u,k,d,v,c,z,w,err⟩

#print axioms initial_high
end YMCS.Torus.ParityClover.Grid
end
