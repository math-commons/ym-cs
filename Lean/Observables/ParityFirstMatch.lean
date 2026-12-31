import ParityWilsonLayer
import ParityPairCancel
/-!
# The initial odd covariance through the Wilson phase cumulant

The error is the original higher-order Taylor bound, with the
grade-six quartic and drift terms eliminated for this choice of rows.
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

theorem initial_match (hl : 2 ≤ l.val) (hg : 0 < g) (a : onGrid S m j hL g) :
    ∃ s : PairStep 1, started S (clusterSample m j hL g) (meshRatio l j) s ∧
      meshRatio l j = running (L:=L) m g * s.output ∧
      ∃ v : FirstRows s, v.Shared ∧ quarticAndDrift v = 0 ∧
      ∃ T : CoreForm s.E s.p.t 0,
        |s.weight * phaseCumulant v T| ≤
          initialPrice S (running (L:=L) m g) (meshRatio l j) 1 ∧
        |s.value.im - s.weight * phaseCumulant v T| ≤
          initialPrice S (running (L:=L) m g) (meshRatio l j) 2 := by
  obtain ⟨s,u,h,d⟩ := start_shared S m j hL hl hg a
  obtain ⟨v,c⟩ := h.resolve (Bare.emptyCarry s 1 zero_lt_one)
  obtain ⟨T,w,_,e⟩ := initial_wilson S u d v
  have z := Flow.pair_zero v c
  rw [z,add_zero] at e
  exact ⟨s,u,d,v,c,z,T,w,e⟩

#print axioms initial_match
end YMCS.Torus.ParityClover.Grid
end
