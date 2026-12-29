import PhysicalVariation
import VacuumGreen
/-! Solve the second variation of the selected graph using only the
inverse at zero. -/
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

include old ht

lemma vertical_bend (a b : Vars M) : (bend B a b).1 = 0 :=
  (critical_path B old ht).second_free a b

lemma high_bend (a b : Vars M) (i : Slot l M) :
    highOp B 0 (bend B a b).2 i.1 i.2 =
    -D₃ (energy l M β τ A) 0 (tangent B a) (tangent B b) (0,Slice.pulse i.1 i.2) := by
  rw [← bend_eq B old ht,← test_axis (highOp B 0 (bend B a b).2) i,highOp,station_zero]
  change inner ℝ (D₁ (Reduced.gradient (energy l M β τ A)) 0 (0,(bend B a b).2)) _ = _
  rw [inner_eq (regular_energy old),← vertical_bend B old ht a b,Prod.mk.eta]

theorem read_bend (a b : Vars M) (i : Slot l M) :
    (bend B a b).2 i.1 i.2 =
      ∑ j : Slot l M, inverseEntry B i j 0 *
        (-D₃ (energy l M β τ A) 0 (tangent B a) (tangent B b) (0,Slice.pulse j.1 j.2)) := by
  let w := highOp B 0 (bend B a b).2
  have e : susceptibility B 0 w = (bend B a b).2 :=
    solve_of_unit (nonsingular_zero B old ht) rfl
  rw [← e]
  refine (apply_op i (susceptibility B 0).toLinearMap w).trans ?_
  refine sum_congr rfl fun j _ => ?_
  exact congrArg (inverseEntry B i j 0 * ·) (high_bend B old ht a b j)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
