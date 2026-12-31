import WilsonMatrix
import CloverMatrix
/-!
# Actual microscopic matrices and the four integrated identities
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


open YMCS.CloverTail.Moments (Mat)
open Cube

def onFaces {N M : Shape} (d : N = M) (K : Mat (Face M)) : Mat (Face N) := by
  subst N
  exact K

def via {N M : Shape} (d : N = M) : Fields M → Face N → ℝ := by
  subst N
  exact fun a f => diff (Transport.links a) f

theorem via_frame {Z : Locations 2} {z : ℝ} {f f' : Frame r Z z} (e : f = f')
    (a : f'.Tangent) (i : Face f.grid) :
    diff (Transport.links (Frame.pullLinear e a)) i = via (congrArg Frame.grid e) a i := by
  subst f
  rfl

theorem coord_first :
    A.startCoord t = via (congrArg Frame.grid (t.before 0)) := by
  funext a i
  let x := Frame.pullLinear (t.before 0) a
  obtain ⟨s,h⟩ := t.lifts 0 x
  have e := (t.back_eq 0 0 (Fin.zero_le _) x s h).trans h.1
  change diff (Transport.links (t.back 0 0 _ x)) i = _
  rw [e]
  exact via_frame (t.before 0) _ _

theorem forms_on_cube {N M : Shape} {m : ℕ+} (d : N = M) (e : M = cube m)
    {p : Fin 2 → Site M} {p' : Fin 2 → Site (cube m)} (f : HEq p p')
    (U : Lift m) (sec : Section U) :
    Moments.Form (via d) (onFaces (d.trans e) (phaseMatrix U)) (state p).H ∧
    Moments.Form (via d) (onFaces (d.trans e) (markMatrix (p' 0) false)) (state p).X ∧
    Moments.Form (via d) (onFaces (d.trans e) (markMatrix (p' 1) true)) (state p).Y := by
  subst N M
  cases eq_of_heq f
  exact ⟨phase_form U sec,mark_form _ false,mark_form _ true⟩

abbrev side (v l : ℕ+) (u w : ℕ) : ℕ+ :=
  ⟨count (separationIndex v l u) (meshIndex l w),by
    have := large (separationIndex v l u) (meshIndex l w)
    omega⟩

theorem cube_grid : (t.edge 0).first.grid = cube (side v l u w) :=
  (congrArg Frame.grid (t.before 0)).trans t.origin_grid

def phase (U : Lift (side v l u w)) : A.CurlMat t :=
  onFaces (A.cube_grid t) (phaseMatrix U)

def mark (h : Bool) : A.CurlMat t :=
  onFaces (A.cube_grid t) (markMatrix
    ((obs (separationIndex v l u) (meshIndex l w) hL).node (if h then 1 else 0)) h)

theorem microscopic_forms (U : Lift (side v l u w)) (sec : Section U) :
    A.InitialForms t (A.phase t U) (A.mark t false) (A.mark t true) := by
  have h := forms_on_cube (congrArg Frame.grid (t.before 0)) t.origin_grid (A.points_eq t) U sec
  constructor <;> rw [coord_first]
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem actual_integrals (hg : 0 < g) (hw : b+n ≤ w) (U : Lift (side v l u w)) (sec : Section U) :
    A.Integrated t ht q (A.phase t U) (A.mark t false) (A.mark t true) b n k :=
  A.integrated_of_forms t ht q hg (A.microscopic_forms t U sec) hw

theorem integrated_exists (hg : 0 < g) (hw : b+n ≤ w) :
    ∃ K X Y : A.CurlMat t, A.Integrated t ht q K X Y b n k := by
  obtain ⟨U,sec⟩ := section_exists (side v l u w)
  exact ⟨_,_,_,A.actual_integrals t ht q hg hw U sec⟩

#print axioms microscopic_forms
#print axioms actual_integrals
#print axioms integrated_exists

end Aligned
end YMCS.Torus.ParityClover.Grid
end
