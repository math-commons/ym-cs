import ParityPhaseHistory
import ParityPhaseCoefficient
/-!
# Pointwise comparison of the signed and Gaussian phase fields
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

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open Carry.Phase YMCS.Curvature.Block
variable (i : Fin (A.h.n+1))

def phaseDifference (Y : t.High i) :=
  (t.signed q i).H Y - (A.centeredFree t ht q i).H Y

theorem phase_high :
    ∃ F : Account (t.edge i).first, ∀ Y : t.High i,
      A.phaseDifference t ht q i Y = F.jetSum ((t.edge i).high (t.pairCores q i) Y) := by
  obtain ⟨F,c⟩ := A.phase_history t ht q i
  refine ⟨F,?_⟩
  intro Y
  have d := residual F ((t.edge i).high (t.pairCores q i) Y) c
    (has_gate (t.system i).move).pos (r.threshold_floor.trans (t.edge i).w.start)
  have k := tendsto_nhds_unique (Flow.phase_limit (s:=t.system i) (t.pairCores q i)
    (q i).realMean Y) d
  exact sub_eq_iff_eq_add'.mpr k

#print axioms phase_high
end Aligned
end YMCS.Torus.ParityClover.Grid
end
