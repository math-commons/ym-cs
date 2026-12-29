import RootInduction
import GaugeProfile
/-! Only the Wilson history, its selected compact branch, and the
links being tested will vary. -/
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
variable {I J : Type} {m : I → Shape} {U V W Z : ∀ i, Set (Scaled l (m i))}
    {u v w z : ∀ i, JointPoint l (m i)}
open Infinitesimal Assembly.Smoothing
variable {Q : ∀ i, Site (fine l (m i)) → Axis → ℝ}
    {f g h : ∀ i, Vars (fine l (m i))}
open RootGauge

structure SelectedStep (l : ℕ+) (τ : ℝ) where
  M : Shape
  n : ℕ
  β : ℝ
  C : Schur.Cov (fine l M)
  F : Field (fine l M) → ℝ
  prev : Inputs.Stage l τ n (fine l M) β C F
  B : Branch l M β τ F

namespace SelectedStep
variable (s : SelectedStep l τ)

abbrev incoming := value s.β s.F
abbrev jointEnergy := energy l s.M s.β τ s.F
abbrev nextValue := value (s.β/l.val) s.B.output

lemma ok : Solved τ (fine l s.M) s.β s.C s.F := Inputs.solved s.prev

lemma regular : ContDiffAt ℝ ω s.incoming 0 := analytic s.ok

lemma metric_le (x y : AngleSlot (fine l M)) :
    dist (siteOf l M x) (siteOf l M y) ≤ dist (fineMark _ x) (fineMark _ y) := by
  rw [siteOf,siteOf,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity)]
  exact mul_le_of_le_one_left dist_nonneg (one_div_le_one_div_of_le zero_lt_one
    (by exact_mod_cast l.property) |>.trans (one_div_one (G := ℝ)).le)

lemma span_le (x y : AngleSlot (fine l M)) :
    dist (siteOf l M x) (siteOf l M y) ≤ 3 * (span x y:ℝ) := by
  rw [dist_comm]
  apply le_trans (metric_le _ _)
  change |(1:ℝ)| * Ward.Path.length _ _ ≤ _
  rw [abs_one,one_mul]
  calc
    _ ≤ ∑ _ : Axis, (span x y : ℝ) :=
      sum_le_sum fun a _ => Nat.cast_le.mpr (le_sup (f := fun i =>
        (YMCS.Ward.Path.offset x.1.1 y.1.1 i).natAbs) (mem_univ a))
    _ = _ := by simp [Axis]

end SelectedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
