import CompactSchur
/-! The actual Hessian entry of the minimized cost, including the motion
of the minimizer. All neighborhoods in this file are allowed to depend
on the history. -/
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

variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
    (ok : Solved τ M (β/l.val) (Schur.step l M τ D) B.output)

include old ht

lemma center_slope (c : AngleSlot M) :
    ∀ᶠ u in 𝓝 0, fderiv ℝ (path B) u (unit c) =
      -(susceptibility B u (mixedColumn B c u)) := by
  filter_upwards [(station_tends B).eventually ((regular_energy old).eventually (by simp)),
    (regular_path B old ht).eventually (by simp), (station_equation B old).eventually_nhds,
    nearby B old ht] with u a d stat inv
  exact center_deriv (L := assemble M) (s := path B) a
    (d.differentiableAt (by simp)) stat inv.1 (unit c)

include ok

lemma force_eq (e : AngleSlot M) :
    force B e =ᶠ[𝓝 0] Reduced.probe (energy l M β τ A) (direction e) ∘ atStationary B := by
  have hb := (Schur.history (tower_properties (data old).2.1).1).1
  refine (Mixed.envelope B hb ok e).symm.trans ?_
  filter_upwards [(station_tends B).eventually ((regular_energy old).eventually (by simp)),
    (regular_path B old ht).eventually (by simp), station_equation B old,
    (value_eq B).eventually_nhds] with u a d stat eq
  rw [EventuallyEq.fderiv_eq eq]
  exact Reduced.envelope (L := assemble M) (s := path B) a
    (d.differentiableAt (by simp)) stat (unit e)

theorem physical_entry (e c : AngleSlot M) :
    entry B e c =ᶠ[𝓝 0] fun u => immediate B e c u -
      inner ℝ (mixedColumn B e u) (susceptibility B u (mixedColumn B c u)) := by
  filter_upwards [(station_tends B).eventually ((regular_energy old).eventually (by simp)),
    (regular_path B old ht).eventually (by simp), (station_equation B old).eventually_nhds,
    nearby B old ht,(force_eq B old ht ok e).eventually_nhds] with u a d stat inv eq
  rw [entry,EventuallyEq.fderiv_eq eq]
  exact Reduced.formula (L := assemble M) (s := path B) a
    (d.differentiableAt (by simp)) stat inv.1 (unit e) (unit c)

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
