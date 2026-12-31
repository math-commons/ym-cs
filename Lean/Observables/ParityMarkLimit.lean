import JetRefineDraw
import ParityKernelMatch
import ParityBareNumerator
/-!
# Exact second coefficient of the two high-field marks

The joint chart supplies a symmetric probe with an error proportional
to the square of its step. Shrinking the step at fixed input gives
the coefficient on the same physical core as the high-field lift.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Bare
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Curvature.Jet
open YMCS.Ward.Path YMCS.HighForm.Series
open PairStep.Inherited
open YMCS.Curvature.Block
variable {s : PairStep 1} (T : CoreForm s.E s.p.t 0) (X : Modes s.l s.M)
open Torus.WilsonLoop.Marked Torus.WilsonLoop.Marked.Ball

variable {a : PairStep.Inherited s} (v : Resolution a)

def pairCore (v : Resolution a) := s.probeCore v.pair

open YMCS.Degrees
lemma chart_piece_limit {n : ℕ}
    {φ : Fin n → Field (Cells.fine s.l s.M) → ℂ} {w : Fin n → ℝ}
    {D : Fin n → AbsoluteSeries.A (TwoFields.Key s.l s.M (AngleSlot s.M))}
    {q : Fin n → Site (Cells.fine s.l s.M)}
    (r : JointRows s.p s.E s.ε φ w D q) (i : Fin n) (wp : 0 < w i)
    (hx : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε)) :
    Tendsto (Probe.second (s.explore (s.probeCore r) (φ i) X)) (𝓝[>] 0)
      (𝓝 ((w i:ℂ) * Torus.WilsonLoop.Marked.piece s.p.s₂ s.ε 0 (D i) 2 X)) := by
  obtain ⟨c,k⟩ := (r.2 0 (by simpa using s.p.room.live.le)).choose_spec
  have read (z : ℝ) (hz : |z| ≤ 1) :
      s.explore (s.probeCore r) (φ i) X z =
        (w i:ℂ) * (BoundMarks.value s.p.s₂ s.ε (z • X) 0 (D i) + c i) := by
    have t := k i _ (Ray.ball_scale X hx hz)
    simp only [Pi.zero_apply,Complex.ofReal_zero] at t
    exact t
  have t : Tendsto (fun h : ℝ => w i * h^2) (𝓝[>] 0) (𝓝 0) := by
    have u : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (u.pow 2).const_mul (w i)
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ t
  filter_upwards [self_mem_nhdsWithin, (eventually_le_nhds zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with h hp hq
  rw [dist_comm,dist_eq_norm]
  exact Ray.quadratic s.p.s₂ s.ε 0 (D i) X (by intro _; simp)
    (high_unit s.src X hx) hp hq (wp) (s.unit_row r i) read

lemma piece_limit (i : Fin 2)
    (hx : X ∈ Gibbs.box (Free s.l s.M) (s.p.ε/s.ε)) :
    Tendsto (Probe.second (s.explore (pairCore v) (s.φ i) X)) (𝓝[>] 0)
      (𝓝 ((s.w i:ℂ) * Torus.WilsonLoop.Marked.piece s.p.s₂ s.ε 0 (v.D i) 2 X)) := by
  exact chart_piece_limit X v.pair i (s.wp i) hx

theorem mark_limit (i : Fin 2) (Y : Free s.l s.M ⊕ Fin 2 → Colour.Triple) :
    Tendsto (Probe.second
      (s.explore (pairCore v) (s.φ i) (BoundMarks.highClip v.P Y))) (𝓝[>] 0)
        (𝓝 (v.markQuad i Y)) := by
  rw [Resolution.markQuad,← Response.Y_two,Resolution.probes,Resolution.factors,
    BoundMarks.marked_piece,v.temp]
  exact piece_limit _ v i (by simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P Y)

theorem bond_limit (Y : Free s.l s.M ⊕ Fin 1 → Colour.Triple) :
    Tendsto (Probe.second
      (s.explore (s.probeCore v.carry) (a.field 0) (BoundMarks.highClip v.P Y))) (𝓝[>] 0)
        (𝓝 (v.bondQuad Y)) := by
  rw [Resolution.bondQuad,← Response.Y_two,Resolution.mixed,Resolution.jointFactors,
    BoundMarks.marked_piece,v.temp]
  exact chart_piece_limit _ v.carry 0 (a.wp 0) (by
    simpa only [v.width,v.temp] using BoundMarks.highClip_mem v.P Y)

#print axioms chart_piece_limit
#print axioms bond_limit
#print axioms piece_limit
#print axioms mark_limit
end YMCS.Torus.ParityClover.Bare
end
