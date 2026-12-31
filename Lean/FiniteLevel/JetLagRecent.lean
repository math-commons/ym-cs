import JetLagRead
import JetLagSegment
/-!
# The shortened incoming fields are sums of exactly n source increments on the patch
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

variable (i : Fin (h.n+1)) {n : ℕ} (hn : n ≤ i.val)
def shortBond (U : t.Domain i) := t.diff i U - (t.pastAt i n hn).bond.field U

def shortMark (j : Fin 2) (U : t.Domain i) :=
  (t.tests i).ref.δ j U - ((t.pastAt i n hn).mark j).field U

lemma local_eq : t.localInput i n hn =
    (t.tests i).response (t.shortBond i hn) (t.shortMark i hn) := rfl

variable (y : t.Trail i.val) (U : t.Domain i) (e : t.reads i U y)
include e

theorem segment_mark (j : Fin 2) :
    t.shortMark i hn j U = ∑ k ∈ segment (h.n+1) i.val n,
      (y.mark j (k.val+1) - y.mark j k) := by
  rw [shortMark,t.previous_mark i hn y U e,t.sample_mark i U y e,
    y.ref_value i.isLt.le j _ (Nat.sub_le i.val n),segment_sum i.isLt.le]
  ring

theorem segment_bond :
    t.shortBond i hn U = ∑ k ∈ segment (h.n+1) i.val n,
      (y.bond (k.val+1) - y.bond k - y.realSource k) := by
  rw [shortBond,t.previous_bond i hn y U e,t.sample_bond i U y e,
    sum_sub_distrib,y.segment_ref i.isLt.le,segment_sum i.isLt.le]
  ring

#print axioms local_eq
#print axioms segment_mark
#print axioms segment_bond
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
