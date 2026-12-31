import WickRoll
/-!
# All four integral identities on actual aligned histories
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical Matrix
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
open YMCS.Curvature.Block.Matching Cluster
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.CloverTail
open YMCS.CloverTail.Wick (finished)
open YMCS.CloverTail.Gaussian (tri tree trilinear)
open YMCS.AnalyticHistory.Powers (Face)

variable {l : ℕ+} {τ : ℝ} {g L : ℝ}
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b n k : ℕ}

open YMCS.Curvature.Block
open PairStep PairStep.Inherited Transport
open ProbabilityTheory
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path) (ht : 0 < τ) (q : t.Readings)


variable {K X Y : A.CurlMat t}
theorem integrated_of_forms (hg : 0 < g) (d : A.InitialForms t K X Y) (hw : b+n ≤ w) :
    A.Integrated t ht q K X Y b n k := by
  refine ⟨d.phase.symm,d.left.symm,d.right.symm,?_,?_,?_,?_⟩
  · intro j _
    rw [A.input_integral t ht q d,A.past_eq,piece,raw_rescale,A.rescale t hg]
  · rw [A.end_integral t ht q d,A.past_eq,piece,raw_rescale,A.rescale t hg,
      add_comm w u,← A.length]
  · intro j _
    rw [A.memory_integral t ht q j d,A.past_eq,piece,old_rescale,A.rescale t hg]
  · intro j hj
    have g₀ := (mem_filter.mp hj).2.1
    rw [A.extra_integral t ht q d j k n (by omega)]
    refine sum_congr rfl fun i _ => ?_
    rw [A.past_eq,piece,piece,added_rescale,A.rescale t hg]

#print axioms integrated_of_forms
end Aligned

/-- One estimate per unmasked triangle, without any of the four response
    identities as a hypothesis and with no window parameters. -/
def bareEstimates (S : LadderScheme l τ 1) (r : Rule S.setup) (hL : 0 < L) (g : ℝ)
    (ht : 0 < τ) (v : ℕ+) (P : Controls) :=
  ∃ ρ D F : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ 0 ≤ D ∧ 0 ≤ F ∧
    ∀ {u w : ℕ} (A : Aligned S r hL g v P u w) (t : A.Path) (q : t.Readings),
      t.SharedReadings q → ∃ K X Y : A.CurlMat t,
        A.InitialForms t K X Y ∧ A.pointwise t ht q K X Y ρ D F

theorem bareEstimates.to_path {ht : 0 < τ} (hg : 0 < g)
    (a : bareEstimates S r hL g ht v P) : pathEstimates S r hL g ht v P := by
  obtain ⟨ρ,D,F,m,x,y,z,t⟩ := a
  refine ⟨ρ,D,F,m,x,y,z,fun b n k u w _ hw A s q e => ?_⟩
  obtain ⟨K,X,Y,d,r⟩ := t A s q e
  exact ⟨K,X,Y,A.integrated_of_forms s ht q hg d (by omega),r⟩

#print axioms bareEstimates.to_path
end YMCS.Torus.ParityClover.Grid
end
