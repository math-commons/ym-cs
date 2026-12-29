import GaugePair
/-! Telescope the gradient changes in the incoming derivative. -/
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
variable {I J : Type} (s : I → SelectedStep l τ)
    {U V W Z : ∀ i, Set (Scaled l (s i).M)}
    {u v w z : ∀ i, JointPoint l (s i).M}
    {Q : ∀ i, Site (fine l (s i).M) → Axis → ℝ}
    {f g h t : ∀ i, Vars (fine l (s i).M)}
variable {f' g' h' t' : ∀ i, Vars (fine l (s i).M)}

set_option maxHeartbeats 700000 in
theorem replace_three (d₀ : 0 < τ)
    (a : GaugePair U f f') (b : GaugePair V g g') (c : GaugePair W h h') :
    Tight (fun i => U i ∪ (V i ∪ (W i)))
      (fun i => D₃ (s i).incoming 0 (f i) (g i) (h i) -
        D₃ (s i).incoming 0 (f' i) (g' i) (h' i)) := by
  obtain ⟨Q0,q0,z0⟩ := a.shift
  obtain ⟨Q1,q1,z1⟩ := b.shift
  obtain ⟨Q2,q2,z2⟩ := c.shift
  have k0 := gradient_three s d₀ b.before c.before q0
  have k1 := gradient_three s d₀ a.after c.before q1
  have k2 := gradient_three s d₀ a.after b.after q2
  have tel := (k0.labels (B := fun i => U i ∪ (V i ∪ (W i))) (by intro i; ac_rfl)).add (
    (k1.labels (B := fun i => U i ∪ (V i ∪ (W i))) (by intro i; ac_rfl)).add (
    k2))
  apply tel.neg.by_eq
  intro i
  rw [change₂₃ (s i).regular (g i) (h i) (Infinitesimal.gradient (Q0 i)),
    change₁₂ (s i).regular (g i) (Infinitesimal.gradient (Q0 i)) (h i),
    change₂₃ (s i).regular (f' i) (h i) (Infinitesimal.gradient (Q1 i)),
    ← z0 i,
    ← z1 i,
    ← z2 i]
  simp only [map_sub,_root_.sub_apply]
  abel

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
