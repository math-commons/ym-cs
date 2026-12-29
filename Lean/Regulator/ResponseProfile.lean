import ResponseColumns
/-! Both changes of representative satisfy the localized comparison,
uniformly even when the chosen fine root varies. -/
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

include hr hR

lemma smooth_column :
    OnFine (fun i => {(Y i).mark (a i)}) (fun i => (Y i).smooth (a i)) := by
  refine ⟨fun _ => Set.singleton_nonempty _,?_⟩
  intro J k e
  refine ⟨r,R/l.val,hr,by positivity,fun j => ?_⟩
  rw [diam_pair]
  exact of_mass ((Y (k j)).rep.row (e j).1 (e j).2) (a (k j))

lemma tree_column :
    OnSites (fun i => {(Y i).mark (a i)}) (fun i => (Y i).gaugeOne (a i)) := by
  refine ⟨fun _ => Set.singleton_nonempty _,?_⟩
  intro J k x t
  refine ⟨r,treePrice l r (R/l.val),hr,by unfold treePrice; positivity,fun j => ?_⟩
  rw [diam_pair]
  exact of_mass (gauge_bound hr.le _ _ _ (Y (k j)).rep (by positivity) (x j) (t j)) _

lemma rooted_column :
    OnSites (fun i => {(Y i).mark (a i)}) (fun i => (Y i).gaugeTwo (o i) (a i)) := by
  refine ⟨fun _ => Set.singleton_nonempty _,?_⟩
  intro J k x t
  refine ⟨r,cutPrice r R,hr,by unfold cutPrice; positivity,fun j => ?_⟩
  rw [diam_pair]
  exact of_mass (cap_mass (o (k j)).1.1 (x j) (colors (Y (k j)).S (t j))
    hr.le hR (fun y d => (Y (k j)).rep.row (y,d) (t j))) _

theorem smoothing_pair :
    GaugePair (fun i => {(Y i).mark (a i)})
      (fun i => (Y i).raw (a i)) (fun i => (Y i).smooth (a i)) :=
  GaugePair.of_right (smooth_column Y hr hR a) (tree_column Y hr hR a)
    (fun i => (Y i).raw_eq _)

theorem rooted_pair :
    GaugePair (fun i => {(Y i).mark (a i)})
      (fun i => (Y i).smooth (a i)) (fun i => (Y i).rooted (o i) (a i)) :=
  GaugePair.of_left (smooth_column Y hr hR a) (rooted_column Y hr hR a o)
    (fun i => (Y i).rooted_eq _ _)

end SmoothedStep
end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
