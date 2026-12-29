import StationaryBend
import JointCubic
/-! The vertical second derivative is localized at both external
inserts. No derivative of the inverse is taken. -/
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
variable {a b : ∀ i, Vars (s i).M} (p₃ : AllStages l τ 3)
    (A₁ : InChart U (fun i => tangent (s i).B (a i)))
    (A₂ : InChart V (fun i => tangent (s i).B (b i)))

include ht in
lemma fixed_green (x : ∀ i, Slot l (s i).M) :
    Local (fun i => {loc (x i)}) (fun i (y : Slot l (s i).M) => loc y)
      (fun i y => inverseEntry (s i).B (x i) y 0) := by
  intro J k y
  obtain ⟨d,K,g,w,t⟩ := common_inverse l ht
  refine ⟨d,K,g,w,fun j => ?_⟩
  rw [diam_pair,dist_comm]
  exact inverse_zero (s (k j)).B (s (k j)).ok ht t (x (k j)) (y j)

include p₃ A₁ A₂

lemma forcing_column :
    Local (fun i => U i ∪ V i) (fun i (y : Slot l (s i).M) => loc y)
      (fun i y => -D₃ (s i).jointEnergy 0
        (tangent (s i).B (a i)) (tangent (s i).B (b i)) (highPulse y)) := by
  intro J k y
  have g := (joint_three (s ∘ k) p₃ (A₁.pull k) (A₂.pull k) (high_chart (s ∘ k) y)).neg
  apply g.shrink
  rintro j x (e|(e|e))
  · exact Or.inr (Or.inr e)
  · exact Or.inl e
  · exact Or.inr (Or.inl e)

include ht

theorem bend_column :
    Local (fun i => U i ∪ V i) (fun i (y : Slot l (s i).M) => loc y)
      (fun i y => (bend (s i).B (a i) (b i)).2 y.1 y.2) := by
  intro J k x
  have b₁ := fixed_green ht (s ∘ k) x
  have b₂ := (forcing_column s p₃ A₁ A₂).pull k
  have t := b₁.contract b₂ (pack_high l (fun j => (s (k j)).M))
    (fun _ => Set.singleton_nonempty _)
  have e := t.by_eq (fun j => read_bend (s (k j)).B (s (k j)).ok ht (a (k j)) (b (k j)) (x j))
  apply e.shrink
  rintro j z (h|h)
  · exact Or.inl h
  · exact Or.inr h

theorem bend_chart :
    InChart (fun i => U i ∪ V i) (fun i => bend (s i).B (a i) (b i)) := by
  refine ⟨fun i => (A₁.hit i).mono Set.subset_union_left,?_⟩
  obtain ⟨d,K,r,k,h⟩ := (bend_column ht s p₃ A₁ A₂).uniform
  intro J w y
  refine ⟨d,K,r,k,fun j => ?_⟩
  dsimp only
  cases y j with
  | inl x => exact h (w j) x
  | inr x =>
    change |(bend (s (w j)).B (a (w j)) (b (w j))).1 x.1 x.2| ≤ _
    rw [vertical_bend _ (s (w j)).ok ht]
    simp only [Pi.zero_apply,abs_zero]
    positivity

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
