import ParityReferenceGrid
import ParityReferenceScale
import ParityReleaseGrid
/-!
# A single standard law and identical marks for the remaining comparison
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

def comparable : ResponseFields (t.High i) :=
  ((A.gaussState t ht q i).normalized (A.markScale t)).fields
    ((t.edge i).high (t.pairCores q i))

theorem same_marks :
    (t.signed q i).X = (A.comparable t ht q i).X ∧
    (t.signed q i).Y = (A.comparable t ht q i).Y :=
  ⟨funext fun Y => (A.real_marks t ht q i Y).1,funext fun Y => (A.real_marks t ht q i Y).2⟩

theorem comparable_read :
    (A.comparable t ht q i).read (t.standard i) =
      (A.markScale t)^2 * (A.gaussFields t ht q i).read (t.standard i) := by
  let v := t.edge i
  let T := t.pairCores q i
  let m := A.gaussState t ht q i
  let a := A.markScale t
  exact (v.increment T ht (m.normalized a)).symm.trans
    ((m.normalized_response ((v.edgeOf ht (v.form T)).K.law 0) a).trans
      (congrArg (a^2 * ·) (v.increment T ht m)))

theorem same_law :
    A.releasedDifference t ht q i =
      ((t.signed q i).read (t.standard i) - (A.comparable t ht q i).read (t.standard i)) /
        distance L (fraction (separationIndex v l u)) := by
  rw [A.comparable_read t ht q i,sub_div]
  unfold releasedDifference physicalReleased physicalFree Linked.fullAt
  rw [physicalScale,markScale,div_mul_eq_mul_div]
  rfl

#print axioms same_marks
#print axioms comparable_read
#print axioms same_law
end Aligned
end YMCS.Torus.ParityClover.Grid
end
