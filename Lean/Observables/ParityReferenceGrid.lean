import ParityReferenceChain
import ParityReferenceStart
import ParitySchurSum
/-!
# Exact matching of the real marks at every physical grid depth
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

def markScale := (t.frame 0).scale * (gap (meshIndex l w):ℝ)^3

theorem paired_start :
    Paired t.startRef (state (A.points t)) (A.markScale t) := by
  let m := separationIndex v l u
  let j := meshIndex l w
  have scale : A.markScale t = Bare.multiplier (grid m j hL).a (t.frame 0).scale
      (distance L (fraction m)) := by
    rw [Bare.multiplier,mesh_distance]
    rfl
  rw [scale]
  have start (a : Fin 2) : t.startRef.φ a =
      Carry.evenPart (Bare.field (grid m j hL).a (t.frame 0).scale 1 (grid m j hL).ref
        (distance L (fraction m)) (labels diagonal shear a) (A.points t a)) :=
    congrArg Carry.evenPart (t.start.2 a)
  constructor
  · rw [start]
    exact clover_lead _ _ _ _ _ diagonal
  rw [start]
  exact clover_lead _ _ _ _ _ shear

variable (i : Fin (A.h.n+1))

def gaussState := t.localState ht q i (state (A.points t))
def gaussFields := t.free ht q i (state (A.points t))

theorem real_marks (Y : t.High i) :
    (t.signed q i).X Y = A.markScale t *
      ((A.gaussFields t ht q i).X Y - (A.gaussState t ht q i).X 0) ∧
    (t.signed q i).Y Y = A.markScale t *
      ((A.gaussFields t ht q i).Y Y - (A.gaussState t ht q i).Y 0) := by
  have k := t.paired_input ht (A.paired_start t) q i
  exact ⟨ReferenceLead.high (t.system i) _ _ k.left (t.pairCores q i) Y,
    ReferenceLead.high (t.system i) _ _ k.right (t.pairCores q i) Y⟩

#print axioms paired_start
#print axioms real_marks
end Aligned
end YMCS.Torus.ParityClover.Grid
end
