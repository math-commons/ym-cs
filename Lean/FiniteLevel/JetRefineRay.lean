import LoopMarkedRayBound
import JetRefineProbe

/-!
# A fourth-order error on the true displaced high line
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ray
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.Evaluation
open Slice.BoundMarks (Live)
open YMCS.Degrees YMCS.Occurrence
variable {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (ε : ℝ) (x : J → ℂ) (T : TwoFields.Mixed l M J) (X : Modes l M)
variable (hx : disk x) (hu : ∀ i, |highArgument (scaleHigh s) ε X i| ≤ 1)

open YMCS.Marked.XJ.Match.Compatible

include hx hu

lemma tail_bound (d : ℕ) {z : ℝ} (hz : |z| ≤ 1) :
    ‖tail s ε x T X d z‖ ≤ ‖T‖ := by
  exact (tsum_of_norm_bounded ((absolute T).1.subtype _).hasSum
    (dominated s ε x T X hx hu d hz)).trans
    ((Summable.tsum_subtype_le (fun m => ‖entry m T‖) _ (fun _ => norm_nonneg _)
      (absolute T).1).trans (absolute T).2)

lemma third {z : ℝ} (hz : |z| ≤ 1) :
    BoundMarks.value s ε (z • X) x T =
      (z:ℂ)*piece s ε x T 1 X + (z:ℂ)^2*piece s ε x T 2 X +
      (z:ℂ)^3*piece s ε x T 3 X + (z:ℂ)^4*tail s ε x T X 4 z := by
  rw [eval,split s ε x T X hx hu 1 hz,split s ε x T X hx hu 2 hz,
    split s ε x T X hx hu 3 hz]
  ring

theorem quadratic {h w : ℝ} {f : ℝ → ℂ} {c : ℂ} (live : 0 < h) (small : h ≤ 1)
    (pos : 0 < w) (bound : ‖T‖ ≤ 1)
    (read : ∀ z, |z| ≤ 1 → f z = (w:ℂ) * (BoundMarks.value s ε (z • X) x T + c)) :
    ‖(w:ℂ) * piece s ε x T 2 X - Probe.second f h‖ ≤ w * h^2 := by
  have a := (abs_of_pos live).trans_le small
  have b : |-h| ≤ 1 := by rwa [abs_neg]
  have e : (w:ℂ) * piece s ε x T 2 X - Probe.second f h =
      -((w:ℂ) * (h:ℂ)^2 / 2) * (tail s ε x T X 4 h + tail s ε x T X 4 (-h)) := by
    have k : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr live.ne'
    rw [Probe.second,read _ a,read _ b,read 0 (by norm_num),
      third s ε x T X hx hu a,third s ε x T X hx hu b,eval,Complex.ofReal_neg,
      Complex.ofReal_zero,zero_mul,zero_add]
    field_simp
    ring
  rw [e,norm_mul,norm_neg,norm_div,norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pos,abs_of_pos live,show ‖(2:ℂ)‖ = 2 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((tail_bound s ε x T X hx hu 4 a).trans bound) ((tail_bound s ε x T X hx hu 4 b).trans bound)))
      (by positivity : 0 ≤ w*h^2/2)).trans_eq (by ring)

#print axioms quadratic
end YMCS.Torus.WilsonLoop.Marked.Ray
