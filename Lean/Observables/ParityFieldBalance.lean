import ParityFieldHistory
/-!
# A pointwise Gaussian contraction with the two older mixed marks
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
variable (k : Option (Fin 2))
open YMCS.Curvature.Jet
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (wide : 2 * radialCost S.setup ≤ stop L g v)
variable {K : ℝ} (k₀ : 0 ≤ K) (m : BoundedLift l τ K)
    {γ D : ℝ} (s : Phase.Spatial S.setup γ D)
    (shared : t.SharedReadings q) (a : Fin 2)
variable (d : i ≤ j)
open YMCS.Curvature.Jet.Response
variable {p : ℕ} (kp : 2 * K^2 ≤ (2:ℝ)^p)


def oldContraction (U : AngleSlot (t.edge j).w.M → ℝ) :=
  (t.edge j).oldPart (t.pairCores q j) U (A.gaussState t ht q j)
    (A.quadratic_states t ht q j) (A.markScale t) (A.priorGaussian t ht q i j d)

def balanceCost (D K γ : ℝ) (p n : ℕ) :=
  let V := t.edge j
  V.fieldPrice γ D K (A.priorPrice j p) +
    2 * (V.couplingFactor D K * A.cloverPrice t i j γ D K n)

open Phase
variable (F : Account (t.edge j).first) (tracks : Tracks F (t.edge j).w.J (A.gaussState t ht q j))
    (U : AngleSlot (t.edge j).w.M → ℝ) (hU : ∀ x, |U x| ≤ 1)
    (n : ℕ) (lag : j.val ≤ i.val+n)

include wide k₀ m s shared kp tracks hU lag in
theorem local_balance :
    let V := t.edge j
    let T := t.pairCores q j
    let R := A.gaussState t ht q j
    let Y := t.priorBond j
    V.releasePrice T ht U R Y F (A.markScale t) +
      |V.fieldDefect T ht U R Y F (A.markScale t) + A.oldContraction t ht q i j d U| ≤
        A.balanceCost t i j D K γ p n := by
  exact (t.edge j).shifted_cost (t.pairCores q j) ht U (t.onInput j)
    (A.gaussState t ht q j) (t.paired_input ht (A.paired_start t) q j) (t.priorBond j)
    (q j) (shared j) F tracks (A.quadratic_states t ht q j) hU s k₀ m
    (A.priorGaussian t ht q i j d) (A.pair_retained t ht q j wide k₀ m kp)
    (fun a => A.corrected_bound t ht q i j wide k₀ m s shared a d n lag)

include wide k₀ m s shared kp hU lag in
theorem fresh_balance (small : Bare.escape ((t.edge j).w.step (t.edge j).d) ≤ 1) :
    |A.mixedTerm t ht q j none (Passage.coarse ((t.edge j).w.step (t.edge j).d) U)
      + A.oldContraction t ht q i j d U| ≤
        Passage.scalarCharge r * running (L:=L) (separationIndex v l u) g +
          A.balanceCost t i j D K γ p n := by
  obtain ⟨F,h⟩ := A.phase_history t ht q j
  have y := A.local_balance t ht q i j wide k₀ m s shared d kp F h U hU n lag
  have w := (t.edge j).generated_uncut (t.pairCores q j) ht U (t.onInput j)
    (A.gaussState t ht q j) (t.paired_input ht (A.paired_start t) q j) (t.priorBond j)
    (q j) (shared j) F h (A.quadratic_states t ht q j) hU small
  have k := (t.edge j).uncut_defect (t.pairCores q j) ht U (A.gaussState t ht q j)
    (t.priorBond j) F (A.markScale t)
  dsimp only at y k
  rw [← k] at y
  unfold mixedTerm Passage.fresh
  simp only [mixedScale]
  refine le_trans ?_ (add_le_add_right y _)
  rw [← add_assoc]
  refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add_left w _))
  apply le_of_eq
  congr 1
  rw [← add_assoc,sub_add_sub_cancel]

#print axioms local_balance
#print axioms fresh_balance
end Aligned
end YMCS.Torus.ParityClover.Grid
end
