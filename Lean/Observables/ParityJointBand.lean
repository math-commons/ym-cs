import ParityJointSum
/-!
# Fixed finite band of response differences

Only the Gaussian complement, including its terminal term, is
subtracted exactly. The signed complement has a geometric price.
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

def complement (b : ℕ) :=
  (∑ i ∈ (middle A.h.n w b)ᶜ, A.physicalFree t ht q i) + A.terminalCoeff t ht q

variable (hu : b ≤ u) (hw : b ≤ w)

def middleDifference :=
  (∑ i : Fin (2*b), A.localDifference t ht q (A.index hu hw i)) - A.complement t ht q b

theorem gaussian_band (hg : 0 < g) :
    wilson (separationIndex v l u) (meshIndex l w) g =
      (∑ i : Fin (2*b), A.physicalFree t ht q (A.index hu hw i)) +
      A.complement t ht q b := by
  rw [A.physical_sum t ht q hg,← Finset.sum_add_sum_compl (middle A.h.n w b),
    middle_sum A.length hu hw,add_assoc]
  rfl

theorem interacting_band (hl : 2 < l.val) (hg : 0 < g) (e : t.SharedReadings q) :
    |interactingError (separationIndex v l u) (meshIndex l w) g hL -
      A.middleDifference t ht q hu hw| ≤
      phasePrice S r P g (distance L (fraction (separationIndex v l u))) +
        Linked.outsideCost r * radius l b * (g/4) := by
  have hs : A.splitCoeff hu hw t q = fun j => A.physicalSigned t q (A.index hu hw j) := by
    funext j
    rw [splitCoeff,physicalSigned,t.signed_step q _ e]
  have h := A.split_error hu hw t q hl hg
  rw [hs] at h
  rw [interactingError,A.gaussian_band t ht q hu hw hg,middleDifference]
  simp only [localDifference,Finset.sum_sub_distrib]
  convert h using 2
  ring

#print axioms gaussian_band
#print axioms interacting_band
end Aligned
end YMCS.Torus.ParityClover.Grid
end
