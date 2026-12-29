import InverseBend
import TangentProfile
/-! All three second-variation corrections are summable with the same
four external marks. -/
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

def curveAt (y : SmoothedStep l τ r R) (a b : AngleSlot y.s.M) :=
  bend y.s.B (unit a) (unit b)

def exchange (y : SmoothedStep l τ r R) (a b c d : AngleSlot y.s.M) :=
  D₃ y.s.jointEnergy 0 (y.liftAt a) (y.curveAt b c) (y.liftAt d) +
  (D₃ y.s.jointEnergy 0 (y.liftAt b) (y.curveAt a c) (y.liftAt d) +
   D₃ y.s.jointEnergy 0 (y.curveAt a b) (y.liftAt c) (y.liftAt d))

include hr hR ht
lemma curve_column (p : AllStages l τ 3) :
    InChart (fun i => {(Y i).mark (a i)} ∪ {(Y i).mark (b i)})
      (fun i => (Y i).curveAt (a i) (b i)) :=
  bend_chart ht (fun i => (Y i).s) p
    (a := fun i => unit (a i)) (b := fun i => unit (b i))
    (tangent_column Y hr hR a) (tangent_column Y hr hR b)

theorem exchange_bound (p : AllStages l τ 3) :
    Tight (fun i => {(Y i).mark (a i)} ∪
      ({(Y i).mark (b i)} ∪ ({(Y i).mark (c i)} ∪ {(Y i).mark (d i)})))
      (fun i => (Y i).exchange (a i) (b i) (c i) (d i)) := by
  have x := joint_three (fun i => (Y i).s) p (tangent_column Y hr hR a)
    (curve_column ht Y hr hR b c p) (tangent_column Y hr hR d)
  have y := joint_three (fun i => (Y i).s) p (tangent_column Y hr hR b)
    (curve_column ht Y hr hR a c p) (tangent_column Y hr hR d)
  have z := joint_three (fun i => (Y i).s) p (curve_column ht Y hr hR a b p)
    (tangent_column Y hr hR c) (tangent_column Y hr hR d)
  exact (x.add ((y.add (z.labels (by intro i; ac_rfl))).labels
    (by intro i; ac_rfl))).labels (by intro i; ac_rfl)

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
