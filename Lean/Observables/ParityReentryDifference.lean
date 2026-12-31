import ParityReentryFree
import ParityReentrySecond
/-!
# Exact unrestricted centeredLoss using the same fields at the previous exit

The zero-background subtraction in the three phase columns
does not change the integrated response.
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
variable (i : Fin (A.h.n+1))

theorem centered_read :
    (A.centeredFree t ht q i).read (t.standard i) =
      (A.comparable t ht q i).read (t.standard i) := by
  let v := t.edge i
  let T := t.pairCores q i
  let m := (A.gaussState t ht q i).normalized (A.markScale t)
  exact (v.increment T ht m.recenter).symm.trans
    ((m.recenter_response ((v.edgeOf ht (v.form T)).K.law 0)).trans (v.increment T ht m))

def centeredLoss := (t.signed q i).difference (A.centeredFree t ht q i) (t.standard i)

theorem centered_difference :
    Integrable (A.centeredLoss t ht q i) (t.standard i) ∧
    A.releasedDifference t ht q i =
      (∫ Y, A.centeredLoss t ht q i Y ∂t.standard i) /
        distance L (fraction (separationIndex v l u)) := by
  letI : IsProbabilityMeasure (t.standard i) := YMCS.Conditioned.full_prob
  obtain ⟨a,b⟩ := A.same_marks t ht q i
  have m : (A.centeredFree t ht q i).Moments (t.standard i) :=
    A.state_moments t q i ((A.gaussState t ht q i).physical (A.markScale t))
  have k := (A.signed_moments t q i).difference m a b
  refine ⟨k.1,?_⟩
  rw [A.same_law t ht q i,centeredLoss,k.2,← A.centered_read t ht q i]

#print axioms centered_read
#print axioms centered_difference
end Aligned
end YMCS.Torus.ParityClover.Grid
end
