import JetRefineBond
/-!
# Approximating the full real reference by the projected covariance series
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace PairStep
open Carry
variable {k : ℤ} (s : PairStep k)

variable {s} {b c : ℝ}
open Inherited

namespace ReferencePair
variable (u : ReferencePair s b c) (v : Resolution (s.otherCarry (u.fixed 0) (u.fixed 1)))
variable {x : AngleSlot s.M → ℝ} (n : ℕ)

def truncate (x : AngleSlot s.M → ℝ) := ((v.directAt (2*(2+n)) x).re:ℂ)

lemma truncated (q : ‖x‖ ≤ s.p.c) :
    ‖u.principal (expPoint s.p.t x) - u.truncate v n x‖ ≤ s.pairError b b (2+n) := by
  let y := s.other (u.fixed 0) (u.fixed 1)
  have h := v.direct_estimate (u:=x) q (2+n)
  rw [y.cross_eq] at h
  rw [principal,evenPart,truncate,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans h

lemma truncated_center (q : ‖x‖ ≤ s.p.c) :
    ‖u.principal (expPoint s.p.t x) - u.principal 1 -
      (u.truncate v n x - u.truncate v n 0)‖ ≤ 2 * s.pairError b b (2+n) := by
  have t := u.truncated v (x:=0) n (by simpa using s.p.room.live.le)
  rw [Continuation.exp_zero] at t
  rw [sub_sub_sub_comm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (u.truncated v n q) t)

#print axioms truncated_center
end ReferencePair
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
