import MixedEarn
import ForwardGerm
import LevelTubeGauge
import ResizedAction
/-!
# Comparing the chosen physical core with the analytic integration center

It suffices for the two center germs to refer to the same branch. We use
analytic continuation on a real ball before identifying any of the cuts.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open ScoreRows ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open Comparison
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {B E U : Branch l M β τ A} {r m H D q t b s z : ℝ}
    {hr : 0 ≤ r} {L : Layer t} {X : Slot l M → OutputSeries M}

theorem AtCore.chosen (c : AtCore B A Q U q m H z D)
    (v : LocalChoice B E L.next.q L.d hr L.σ (L.b/4) t X)
    (pt : 0 < t) (ps : 0 < s)
    (inside : ∀ {x : Space M}, ‖x‖ < s → Small q (lift x))
    (valid : ∀ {x : Space M}, ‖x‖ < s → Small L.next.q (lift x))
    {x : Space M} (hx : ‖x‖ < s) :
    U.center (lift x) = E.center (lift x) ∧ Q (lift x) = E.output (lift x) := by
  let f := rawPoint ∘ continued X (L.σ*(L.b/4)) t
  have pp : 0 < L.σ*(L.b/4)*t :=
    mul_pos (mul_pos L.factor (div_pos L.input (by norm_num))) pt
  have analytic (y : Space M) (hy : ‖y‖ < s) : FieldAt f y := by
    have w := v.valid _ (valid hy)
    rw [inverse_coords] at w
    have d := continued_regular (X := X) y pp w
    exact fun e i j => (raw_regular _ e i j).comp y d
  have germ : ∀ᶠ y in 𝓝 (0 : Space M), f y = B.center (lift y) := by
    have u₀ : Tendsto lift (𝓝 (0 : Space M)) (𝓝 1) := by
      simpa only [lift_zero] using (cont_lift.tendsto (0:Space M))
    filter_upwards [u₀.eventually (chart_agrees v.series pp)] with y k
    rwa [choose,inverse_coords] at k
  have same : U.center (lift x) = E.center (lift x) := by
    rw [v.center _ (valid hx),choose,inverse_coords]
    exact c.agrees ps inside analytic germ hx
  refine ⟨same,?_⟩
  rw [c.output _ (inside hx),Branch.output,Branch.output,same]

theorem AtCore.disk (c : AtCore B A Q U q m H z D)
    (v : LocalChoice B E L.next.q L.d hr L.σ (L.b/4) t X)
    (pt : 0 < t) (pb : 0 < b) (bs : b < s)
    (inside : ∀ {x : Space M}, ‖x‖ < s → Small (q/2) (lift x))
    (valid : ∀ {x : Space M}, ‖x‖ < s → Small L.next.q (lift x))
    (pq : 0 < q) {W : Comparison.Window l M} {ε δ : ℝ}
    (physical : YMCS.Level.PureGuard.Physical U W (q/2) ε δ) :
    ExactDisk E W b ε δ ∧
    ∀ (u : AngleSlot M → ℝ), Propagation.Box u →
      Q (lift (atField b u)) = E.output (lift (atField b u)) := by
  have same (u : AngleSlot M → ℝ) (hu : Propagation.Box u) :=
    c.chosen v pt (pb.trans bs) (fun h => small_mono (inside h) (half_le_self pq.le))
      valid (in_window pb hu bs)
  constructor
  · intro u hu
    have a := physical _ (inside (in_window pb hu bs))
    rw [(same u hu).1] at a
    exact a
  exact fun u hu => (same u hu).2

#print axioms AtCore.chosen
#print axioms AtCore.disk
end
end YMCS.Torus.Vacuum.Slice.Continuation
