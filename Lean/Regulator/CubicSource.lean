import CubicIdentity
import SourceRadial
/-! No upper bound on the incoming cubic is needed in this estimate.
It is used only in the homogeneous contraction. -/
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

include hr hR ht

theorem cubic_marks : OnMarks l τ r R 2 := by
  intro I Y a v
  have p := (remainder_est3 ht Y hr hR a (fun i => v i 0) (fun i => v i 1)).scale l.val
  have q := (mismatch_three (tangent_column Y hr hR a)
    (tangent_column Y hr hR (fun i => v i 0))
    (tangent_column Y hr hR (fun i => v i 1))).scale τ⁻¹
  have k := (p.add q).by_eq (fun i => cubic_identity ht (Y i) (a i) (v i))
  apply k.shrink
  rintro i x (e|⟨j,rfl⟩)
  · exact Or.inl e
  fin_cases j
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem cubic_source (l : ℕ+) : RootGauge.Sources l τ r R 2 :=
  sources_of_marks (cubic_marks ht hr hR)

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
