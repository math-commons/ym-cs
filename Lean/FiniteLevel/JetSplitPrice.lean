import JetSplitLayer
/-!
# Double imaginary products and all higher corrections are quadratically small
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
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open PairStep YMCS.Curvature.Scales

def pairLoss (δ F X Y E : ℝ) :=
  X * X * E * (powerPrice δ 8 / F^4) +
  X * Y * E * (powerPrice δ 6 / F^3) +
  Y * X * E * (powerPrice δ 6 / F^3) +
  Y * Y * E * (powerPrice δ 4 / F^2)

lemma loss_mono {δ u X Y x y a b : ℝ} (d : 0 < δ) (f : 0 < u)
    (q : 0 < x) (t : 0 < y) (pos : 0 < a) (k : x ≤ X) (m : y ≤ Y) (g : a ≤ b) :
    pairLoss δ u x y a ≤ pairLoss δ u X Y b := by
  have := powerPrice_pos d 4
  have := powerPrice_pos d 6
  have := powerPrice_pos d 8
  have := t.trans_le m
  have := q.trans_le k
  have := pos.trans_le g
  unfold pairLoss
  gcongr

variable {r : Rule p} {z ρ : ℝ} {X : Locations 2}
namespace Layer
variable (w : Layer r X z ρ) (d : State r X z w.Y w.β)
variable (R : Reference d.frame) (S : RealBond d.frame)

theorem pair_error :
    (w.splitTests d R S).pairError ≤ r.pairPrice * z^2 * (w.x^4*exp (-(r.c*w.x))) := by
  have t : weight (r.leaf z w.β) ≤ r.K * (w.F*w.x^3) := w.leaf_price d 0
  have u := w.fp
  have m := loss_mono p.room.scale u (weight_pos (r.leaf_pos w.hz w.start))
    (weight_pos (r.oddLeaf_pos w.hz w.prev.pos)) (exp_pos _)
    t w.odd_leaf.le ((w.decay_pair d).trans w.decay_double)
  refine m.trans_eq ?_
  unfold pairLoss Rule.pairPrice x
  field_simp
  ring

theorem split_error (v : (w.splitTests d R S).Terms) :
    |(w.increment d).im - v.total| ≤
      r.meanPrice * z^2 * (w.x*exp (-(r.c*w.x))) +
      r.pairPrice * z^2 * (w.x^4*exp (-(r.c*w.x))) :=
  ((w.splitTests d R S).error v).trans (add_le_add (w.mean_error d R S) (w.pair_error d R S))

#print axioms pair_error
#print axioms split_error
end Layer
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
