import JetRefineValues
import JetRefineProbe
/-!
# Choosing the same chart for an entire quadratic probe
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

open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball
open YMCS.Degrees
variable {n : ℕ}
    {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)}


def probeCore (r : JointRows s.p s.E s.ε φ w D q) : CoreForm s.E s.p.t 0 :=
  (r.2 0 (by simpa using s.p.room.live.le)).choose

lemma unit_row (r : JointRows s.p s.E s.ε φ w D q) (i : Fin n) : ‖D i‖ ≤ 1 := by
  let f := fun j => YMCS.SpatialCost.cost
    (BoundMarks.toll s.p.s₂ (TwoFields.corners s.l s.M) (q j)) (D j)
  have b (j) : ‖D j‖ ≤ f j := YMCS.SpatialCost.boundNorm _ _
  have p (j) (_ : j ∈ (univ : Finset (Fin n))) := (norm_nonneg _).trans (b j)
  refine (b i).trans ((single_le_sum p (mem_univ i)).trans ?_)
  exact (le_mul_of_one_le_left (sum_nonneg p) (one_le_exp (by norm_num : (0:ℝ) ≤ 8))).trans r.1

abbrev InputField (s : PairStep k) := Field (Cells.fine s.l s.M) → ℂ

def Near (f g : s.InputField) (δ : ℝ) :=
  ∀ T : CoreForm s.E s.p.t 0, ∀ X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε),
    ‖f (Comparison.displaced T s.ε X) - g (Comparison.displaced T s.ε X)‖ ≤ δ

def explore (T : CoreForm s.E s.p.t 0) (f : s.InputField) (X : Modes s.l s.M) (t : ℝ) :=
  f (Comparison.displaced T s.ε (t • X))

def response (T : CoreForm s.E s.p.t 0) (f : s.InputField) (m : ℕ) (X : Modes s.l s.M) :=
  Probe.second (s.explore T f X) (1/s.β^m)

lemma chart_reach (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M)
    (hx : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε)) :
    ∃ u : AngleSlot (Cells.fine s.l s.M) → ℝ, ‖u‖ ≤ s.p.c ∧
      Equivalent (Comparison.displaced T s.ε X) (expPoint s.p.t u) := by
  obtain ⟨_,e⟩ := s.move.coordinates s.pos s.p.room.live s.same
  obtain ⟨u,a,b,_⟩ := (e.motion 0 (by simpa using s.p.room.live.le) T X hx).2
  exact ⟨u,a,b⟩

#print axioms unit_row
#print axioms chart_reach
end PairStep
end YMCS.Marked.XJ.Match.Compatible
end
