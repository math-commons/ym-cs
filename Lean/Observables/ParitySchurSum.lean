import ParitySchurSite
/-!
# Full Gaussian sum on the marked interacting history

The input coordinates of the chosen readings determine the Gaussian
steps. The algebraic identity holds before any band selection.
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

def physicalScale := ((t.frame 0).scale * (gap (meshIndex l w):ℝ)^3)^2 /
  distance L (fraction (separationIndex v l u))

def gaussianCoeff (i : Fin (A.h.n+1)) :=
  A.physicalScale t * (t.schur ht (t.pairCores q)).value (state (A.points t)) i

def terminalCoeff :=
  A.physicalScale t * (t.schur ht (t.pairCores q)).boundary (state (A.points t))

theorem gaussian_sum (hg : 0 < g) :
    wilson (separationIndex v l u) (meshIndex l w) g =
      (∑ i, A.gaussianCoeff t ht q i) + A.terminalCoeff t ht q := by
  let m := separationIndex v l u
  let j := meshIndex l w
  obtain ⟨R,e⟩ := (t.schur ht (t.pairCores q)).ordered (state (A.points t))
  have k := state_mesh m j hL hg t.origin_grid (A.points_eq t) (A.scale_eq t) R
  rw [R.ledger_sum,e] at k
  simp only [List.sum_ofFn] at k
  apply mul_left_cancel₀ (geom m hL).distance_pos.ne'
  rw [k]
  simp only [gaussianCoeff,terminalCoeff,← Finset.mul_sum,← mul_add,← mul_assoc,
    physicalScale]
  rw [mul_div_cancel₀ _ (geom m hL).distance_pos.ne']

#print axioms gaussian_sum
end Aligned
end YMCS.Torus.ParityClover.Grid
end
