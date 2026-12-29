import RootRemainderFour
import QuarticExchange
import MismatchQuartic
/-! The three bend terms, the two changes of gauge, and the local
mismatches exhaust the physical quartic source. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open YMCS.Variation Assembly.Smoothing.MatrixData
variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
open Continuation
open Real
variable {b r : ℝ} {e : Site M × Axis} {T : Series (Letter l M)}
open RootGauge Infinitesimal Assembly.Smoothing
variable {I J : Type} {R : ℝ}
namespace SmoothedStep
variable (Y : I → SmoothedStep l τ r R) (hr : 0 < r) (hR : 0 ≤ R)
    (a b c d : ∀ i, AngleSlot (Y i).s.M) (o : ∀ i, AngleSlot (fine l (Y i).s.M))
    (ht : 0 < τ)

include ht in
set_option maxHeartbeats 600000 in
theorem quartic_identity (y : SmoothedStep l τ r R)
    (a : AngleSlot y.s.M) (v : ListOf y.s.M 3) :
    RootGauge.source 3 y.s.B y.S a v =
    y.exchange a (v 0) (v 1) (v 2) +
    ((l.val:ℝ) * y.remainder4 a (v 0) (v 1) (v 2) +
      τ⁻¹ * ∑ e : Site y.s.M × Axis, D₄ (cost l e) 0
        (y.liftAt a) (y.liftAt (v 0)) (y.liftAt (v 1)) (y.liftAt (v 2))) := by
  have q : RootGauge.coeff 3 (y.s.β/l.val) y.s.B.output a v =
      D₄ y.s.nextValue 0 (unit a) (unit (v 0)) (unit (v 1)) (unit (v 2)) := by
    simp only [RootGauge.coeff,Mixed.derivative,iteratedFDeriv_succ_apply_right]
    rfl
  have u : RootGauge.coeff 3 (y.s.β/l.val) y.s.B.output a v =
      y.exchange a (v 0) (v 1) (v 2) +
      D₄ y.s.jointEnergy 0 (y.liftAt a) (y.liftAt (v 0)) (y.liftAt (v 1)) (y.liftAt (v 2)) := by
    rw [q,exchange,add_assoc,add_assoc]
    exact at_quartic y.s.B y.s.ok ht _ _ _ _
  rw [RootGauge.source,u,split_four y.s,RootGauge.applyAt,remainder4]
  simp only [expand_three y]
  change _ + ((l.val:ℝ) * D₄ y.s.incoming 0 (y.raw a) (y.raw (v 0)) (y.raw (v 1))
    (y.raw (v 2)) + _) - (l.val:ℝ) * (∑ o, y.smooth a o * _) = _
  rw [mul_sub]
  abel

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
