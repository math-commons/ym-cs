import PathCovariance
/-!
# The remaining spatial input is a deterministic Wilson kernel estimate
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

open YMCS.AnalyticHistory.Powers (feet)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail.Spatial (Cov Kernel Regular len rate)
open Real (exp)

open Cube
variable {a c C B : ℝ}

theorem regular_pointwise (hg : 0 < g) (hl : 1 < l.val)
    (ha : 0 < a) (hc : 0 < c) (hb : 0 < B) (d : CurlBounds S ht g a c C)
    (U : Lift (Aligned.side v l u w)) (k : Spatial.Regular B (phaseMatrix U)) :
    let D := Spatial.price g (padded v τ a c C) B c
    A.pointwise t ht q (A.phase t U) (A.mark t false) (A.mark t true) (rate l) D D := by
  intro D
  let e := A.cube_grid t
  have ha' := ha.trans_le (padded_ge v τ a c C)
  intro i hi j hj m hm
  apply Spatial.geometric (Spatial.rate_pos l).le (Spatial.rate_lt hl)
    (Spatial.price_pos hg ha' hc hb).le
  have f (i) (h : i ∈ range (w+u+1)) :=
    move_covariance e.symm (A.path_covariance t ht q ha hc d i (Nat.le_of_lt_succ (mem_range.mp h)))
  let p := testPoints (separationIndex v l u) (meshIndex l w)
  unfold YMCS.CloverTail.Wick.weight
  change |trilinear (onFaces e (phaseMatrix U)) (onFaces e (markMatrix (p 0) false))
    (onFaces e (markMatrix (p 1) true)) (factor g l w)
    (A.curls t ht q i) (A.curls t ht q j) (A.curls t ht q m)| ≤ _
  rw [move_trace]
  exact Spatial.label_bound hg ha' hc hb (f i hi) (f j hj) (f m hm) k (phase_symm U)
    (p 0) (p 1) (Cube.separated v l u w)

#print axioms regular_pointwise
end Aligned

/-- A uniform spatial property of the bare, deterministic quadratic phase.
    The section may depend on the size of the lattice. -/
def WilsonRegular : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ m : ℕ+, 16 ≤ m.val →
    ∃ U : Cube.Lift m, Cube.Section U ∧ Spatial.Regular B (Cube.phaseMatrix U)

open Aligned
theorem WilsonRegular.paths (e : WilsonRegular) (hg : 0 < g) (hl : 1 < l.val)
    {ht : 0 < τ} {a c C : ℝ} (ha : 0 < a) (hc : 0 < c) (d : CurlBounds S ht g a c C) :
    pathEstimates S r hL g ht v P := by
  obtain ⟨B,hb,f⟩ := e
  let D := Spatial.price g (padded v τ a c C) B c
  have hn : 0 ≤ D := (Spatial.price_pos hg (ha.trans_le (padded_ge _ _ _ _ _)) hc hb).le
  refine bareEstimates.to_path hg ⟨Spatial.rate l,D,D,(Spatial.rate_pos _).le,
    Spatial.rate_lt hl,hn,hn,?_⟩
  intro u w A t q _
  have h : 16 ≤ (Aligned.side v l u w).val := by
    change 16 ≤ count (separationIndex v l u) (meshIndex l w)
    rw [mesh_count]
    exact le_trans (Nat.le_mul_of_pos_right 16 v.property)
      (Nat.le_mul_of_pos_left _ (pow_pos l.property _))
  obtain ⟨U,s,k⟩ := f (Aligned.side v l u w) h
  exact ⟨_,_,_,A.microscopic_forms t U s,A.regular_pointwise t ht q hg hl ha hc hb d U k⟩

#print axioms WilsonRegular.paths
end YMCS.Torus.ParityClover.Grid
end
