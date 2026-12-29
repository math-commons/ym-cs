import CoreReference
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}
open Real
variable {N : Shape} {W : Laws N} {X Y : Laws M} {g : Test M}
    {R : Field M → ℝ} {p : Budget} {B D : ℝ}

structure Terminal {N : Shape} (p : Budget) (W : Laws N) (X Y : Laws M) (B : ℝ) where
  g : Test M
  R : Field M → ℝ
  U : ℝ
  D : ℝ
  inner : Core Y g R
  outer : Checks W X Y g.rest U D
  dp : 0 ≤ D
  ds : D ≤ p.d*B
  small : 2*exp (-D) ≤ 1/10
  tiny : exp (p.cap B) + exp (U-D/2) ≤ 1/10

namespace Terminal

variable (t : Terminal p W X Y B) (r : Grid p W X Y B)

def ref := Core.mainTerm Y t.g t.R

include r

theorem anchors : 0 < ‖t.ref‖ ∧ W.scale Y ≤ 11/9 * ‖t.ref‖ ∧
    ‖t.g.signed Y - t.ref‖ ≤ ‖t.ref‖ / 10 := by
  have h := t.inner.reference r t.outer.prob t.ds t.small
  rw [ref,Core.norm_main Y h.1]
  exact ⟨mul_pos h.1 (norm_pos_iff.mpr r.live.1),h.2,t.inner.signed⟩

include t in
theorem small_return :
    (X.sub Y).mass + t.g.rest.variation Y ≤ W.scale Y / 10 := by
  have a := t.outer.gain r.good r.positive r.physical.run t.dp
  have b := Laws.scale_pos r.positive Y
  have d := (div_le_iff₀ b).mp a
  linarith only [r.discrepancy,d,mul_le_mul_of_nonneg_left t.tiny b.le]

theorem disk : ‖W.trace - t.ref‖ ≤ 2/9 * ‖t.ref‖ := by
  have u := t.anchors r
  have x : X.trace = W.trace := r.physical.run.totals.1
  have q := Laws.diff_trace X Y
  have v := t.g.rest.signed_le Y
  rw [Test.rest_signed] at v
  rw [← x]
  have a := dist_triangle X.trace Y.trace (t.g.signed Y)
  have b := dist_triangle X.trace (t.g.signed Y) t.ref
  simp only [dist_eq_norm] at a b
  linarith only [u.2.1,u.2.2,a,b,v,q,t.small_return r]

include t in
theorem calibrate :
    0 < ‖W.trace‖ ∧ W.scale Y ≤ 11/7 * ‖W.trace‖ := by
  have a := t.anchors r
  have b := norm_sub_norm_le t.ref W.trace
  rw [norm_sub_rev] at b
  constructor
  · linarith only [t.disk r,a.1,b]
  · linarith only [t.disk r,a.2.1,b]

end Terminal

end
end YMCS.Torus.Vacuum.Comparison
