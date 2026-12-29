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
theorem replace_four (d₀ : 0 < τ) (p : AllStages l τ 3)
    (a : GaugePair U f f') (b : GaugePair V g g') (c : GaugePair W h h') (d : GaugePair Z t t') :
    Tight (fun i => U i ∪ (V i ∪ (W i ∪ (Z i))))
      (fun i => D₄ (s i).incoming 0 (f i) (g i) (h i) (t i) -
        D₄ (s i).incoming 0 (f' i) (g' i) (h' i) (t' i)) := by
  obtain ⟨Q0,q0,z0⟩ := a.shift
  obtain ⟨Q1,q1,z1⟩ := b.shift
  obtain ⟨Q2,q2,z2⟩ := c.shift
  obtain ⟨Q3,q3,z3⟩ := d.shift
  have k0 := gradient_four s d₀ p b.before c.before d.before q0
  have k1 := gradient_four s d₀ p a.after c.before d.before q1
  have k2 := gradient_four s d₀ p a.after b.after d.before q2
  have k3 := gradient_four s d₀ p a.after b.after c.after q3
  have tel := (k0.labels (B := fun i => U i ∪ (V i ∪ (W i ∪ (Z i)))) (by intro i; ac_rfl)).add (
    (k1.labels (B := fun i => U i ∪ (V i ∪ (W i ∪ (Z i)))) (by intro i; ac_rfl)).add (
    (k2.labels (B := fun i => U i ∪ (V i ∪ (W i ∪ (Z i)))) (by intro i; ac_rfl)).add (
    k3)))
  apply tel.neg.by_eq
  intro i
  rw [fourth₃₄ (s i).regular (g i) (h i) (t i) (Infinitesimal.gradient (Q0 i)),
    fourth₂₃ (s i).regular (g i) (h i) (Infinitesimal.gradient (Q0 i)) (t i),
    fourth₁₂ (s i).regular (g i) (Infinitesimal.gradient (Q0 i)) (h i) (t i),
    fourth₃₄ (s i).regular (f' i) (h i) (t i) (Infinitesimal.gradient (Q1 i)),
    fourth₂₃ (s i).regular (f' i) (h i) (Infinitesimal.gradient (Q1 i)) (t i),
    fourth₃₄ (s i).regular (f' i) (g' i) (t i) (Infinitesimal.gradient (Q2 i)),
    ← z0 i,
    ← z1 i,
    ← z2 i,
    ← z3 i]
  simp only [map_sub,_root_.sub_apply]
  abel

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
