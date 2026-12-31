import ParityBondSum
import ParityPolarHistory
/-!
# Pair recursion on the actual diagonal and shear clover ladders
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
open YMCS.Curvature.Block YMCS.Degrees YMCS.SeriesGradient Retained
open Torus.WilsonLoop.Marked YMCS.AbsoluteComposition
variable (i j : Fin (A.h.n+1))

def pairAt := pairGap (t.priorBond i) (A.gaussState t ht q i) (A.markScale t)

def radial (B : (t.edge i).last.Tangent) :=
  (A.markScale t)^2 * (Ball.factor (t.edge i).radius - 1) *
    (t.edge i).newPair (t.pairCores q i) ht (A.gaussState t ht q i) B

def residual (F : Series (AngleSlot (t.edge i).w.M)) (B : (t.edge i).last.Tangent) :=
  (evaluateReal F (Retained.direction S.setup.t B)).re

theorem pair_start (B : (t.edge 0).first.Tangent) : A.pairAt t ht q 0 B = 0 := by
  obtain ⟨x,h⟩ := A.start_state t ht q
  rw [pairAt,h,pairGap,t.initial_prior (A.empty t)]
  have e : Retained.jet (fun _ => 0) B = 0 := by
    apply Tendsto.limUnder_eq
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun r => by simp [Probe.second])
  rw [e]
  change (0:ℂ).re - (A.markScale t)^2 * (0 - 0) = 0
  simp

theorem pair_update :
    ∃ F : Series (AngleSlot (t.edge i).w.M), PairRemainder (t.system i) F ∧
      ∀ j : Fin (A.h.n+1), ∀ (n : i.val+1 = j.val) (B : (t.edge j).first.Tangent),
        let C := Frame.pullTangent (t.join i j n) B
        A.pairAt t ht q j B = A.pairAt t ht q i (lowLift (t.edge i).w.D C) +
          (A.radial t ht q i C + A.residual t i F C) := by
  have k := t.paired_input ht (A.paired_start t) q i
  obtain ⟨F,h,e⟩ := (t.edge i).error_step (t.pairCores q i) ht (t.onInput i)
    (A.gaussState t ht q i) (q i).realPair k (t.priorBond i) (A.quadratic_states t ht q i)
  refine ⟨F,h,?_⟩
  intro j n B
  unfold pairAt gaussState
  rw [t.gap_next ht q i j n]
  exact (e (Frame.pullTangent (t.join i j n) B)).trans (add_assoc _ _ _)

#print axioms pair_start
#print axioms pair_update
end Aligned
end YMCS.Torus.ParityClover.Grid
end
