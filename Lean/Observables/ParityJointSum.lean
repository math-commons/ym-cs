import ParityJointSteps
import ParitySchurSum
/-!
# Perturbative error as a sum of discrepancies between responses

The bound contains no mesh-dependent constants. It measures the
cost of passing from the complex signed integrals to their real
five-term readings. The local discrepancies still need estimates.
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

def physicalSigned (i : Fin (A.h.n+1)) :=
  (t.signed q i).read (cutLaw (t.system i)) /
    distance L (fraction (separationIndex v l u))

def physicalFree (i : Fin (A.h.n+1)) :=
  A.physicalScale t * (t.free ht q i (state (A.points t))).read (t.standard i)

def localDifference (i : Fin (A.h.n+1)) :=
  A.physicalSigned t q i - A.physicalFree t ht q i

def balance := (∑ i, A.localDifference t ht q i) - A.terminalCoeff t ht q

theorem physical_sum (hg : 0 < g) :
    wilson (separationIndex v l u) (meshIndex l w) g =
      (∑ i, A.physicalFree t ht q i) + A.terminalCoeff t ht q := by
  rw [A.gaussian_sum t ht q hg]
  simp only [physicalFree,gaussianCoeff,t.schur_step]

theorem signed_price (hg : 0 < g) (e : t.SharedReadings q) :
    |scaled (separationIndex v l u) (meshIndex l w) g hL - ∑ i, A.physicalSigned t q i| ≤
      phasePrice S r P g (distance L (fraction (separationIndex v l u))) := by
  let m := separationIndex v l u
  let j := meshIndex l w
  let d := distance L (fraction m)
  have hd : 0 < d := (geom m hL).distance_pos
  have est := t.approximation q (run_pos m hL hg)
  rw [initial_value _ _ hL hg] at est
  simp only [physicalSigned,← t.signed_step q _ e,← Finset.sum_div]
  generalize hq : ∑ i, (q i).total = x
  change |d * scaled m j g hL - ∑ i, (q i).total| ≤ _ at est
  rw [hq] at est
  rw [show scaled m j g hL - x / d = (d * scaled m j g hL - x) / d by
    rw [sub_div,mul_div_cancel_left₀ _ hd.ne']]
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact est.trans_eq (by unfold d m running phasePrice; ring)

theorem interacting_balance (hg : 0 < g) (e : t.SharedReadings q) :
    |interactingError (separationIndex v l u) (meshIndex l w) g hL - A.balance t ht q| ≤
      phasePrice S r P g (distance L (fraction (separationIndex v l u))) := by
  rw [interactingError,A.physical_sum t ht q hg,balance]
  simp only [localDifference,Finset.sum_sub_distrib]
  convert A.signed_price t q hg e using 2
  ring

#print axioms physical_sum
#print axioms signed_price
#print axioms interacting_balance
end Aligned
end YMCS.Torus.ParityClover.Grid
end
