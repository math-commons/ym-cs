import JetLagSum
/-!
# What the removed field reads, for every input on the gauge patch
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

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow

variable (i : Fin (h.n+1)) {n : ℕ} (hn : n ≤ i.val) (y : t.Trail i.val)

lemma pastAt_read (j : Option (Fin 2)) :
    (t.pastAt i n hn).read (Frame.move (t.before i).symm (y.pt i)) j =
      (t.past (i.val-n) 0 (by omega)).read (y.pt (i.val-n)) j := by
  rw [pastAt,Old.move_read]
  have cancel {f : Frame r X z} {a b : ℕ} (e : a = b) (q : t.frame b = f) :
      Frame.move ((congrArg t.frame e).trans q).symm (Frame.move q (y.pt b)) = y.pt a := by
    subst b
    subst f
    rfl
  rw [cancel (Nat.sub_add_cancel hn)]
  exact y.past_read i.isLt.le (Nat.sub_add_cancel hn).le j

variable (U : t.Domain i) (e : t.reads i U y)
include e

lemma previous_bond :
    (t.pastAt i n hn).bond.field U =
      y.bond (i.val-n) - y.reference (i.val-n) (by omega) := by
  refine (t.read_test i U y e _ (t.pastAt i n hn).bond.valid.2).trans ?_
  exact t.pastAt_read i hn y none

lemma previous_mark (j : Fin 2) :
    ((t.pastAt i n hn).mark j).field U =
      y.mark j (i.val-n) - (t.refAt (i.val-n) (by omega)).value (y.pt (i.val-n)) j := by
  refine (t.read_test i U y e _ ((t.pastAt i n hn).mark j).valid.2).trans ?_
  exact t.pastAt_read i hn y (some j)

#print axioms pastAt_read
#print axioms previous_bond
#print axioms previous_mark
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
