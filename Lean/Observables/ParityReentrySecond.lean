import ParityReentryOutput
/-!
# Second signed response from four unnormalized integrals at the first cut

Each conditional mean divides by the same signed partition function.
The pair subtracts their product. The phase uses the partition
function itself. Its normalization cancels against its value at one.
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
open YMCS.Curvature.Block
variable (j : Fin (A.h.n+1)) (hj : j.val = 1) (Y : t.High j)

theorem second_signed :
    let u := t.signed q j
    let s := t.system 0
    let D := s.window.cut.applyK (heat s.τ s.ε) s.laws.a
    ReentryData D (fun a => s.conditional (s.φ a)) (s.cross (s.φ 0) (s.φ 1))
      (t.reentry 0 j hj.symm q Y) (u.H Y) (u.XY Y) (u.HX Y) (u.HY Y) (u.HXY Y) := by
  have eq := t.second_real (A.initial_constant t) (A.empty t) j hj
  have h := t.previous 0 j hj.symm q Y eq
  have live := near_chart (p:=S.setup) (N:=(t.edge 0).w.M) (has_gate (t.system 0).move)
  refine substitute_data (a:=(t.system 0).covariance 1) h (fun a => ?_) ?_
  · filter_upwards [live] with V m
    exact (t.edge 0).exactStep.raw a V (in_patch m)
  filter_upwards [live] with V m
  exact (t.first_exact (A.empty t) V (in_patch m)).trans (by rw [PairStep.cross_eq])

#print axioms second_signed
end Aligned
end YMCS.Torus.ParityClover.Grid
end
