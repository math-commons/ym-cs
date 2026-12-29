import SelectedStep
/-! Physical incoming derivatives on arbitrary localized columns.
The Hessian is already known at every depth. The cubic version
can be used after the degree-three induction. -/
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

lemma pay_rate {d L : ℝ} (δ : ℝ) (p : 0 < δ) (a : d ≤ 3 * L) :
    -δ * L ≤ -(δ/3) * d := by nlinarith

lemma basis_two (p : 0 < τ) (a b : ∀ i, AngleSlot (fine l (s i).M)) :
    Tight (fun i => {siteOf l (s i).M (a i),siteOf l (s i).M (b i)})
      (fun i => D₂ (s i).incoming 0 (unit (a i)) (unit (b i))) := by
  obtain ⟨d,K,hd,k,h⟩ := vacuum_pair p
  refine ⟨d/3,K,by positivity,k.le,fun i => ?_⟩
  rw [diam_pair]
  exact (h (s i).ok (b i) (a i)).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (pay_rate d hd (SelectedStep.span_le _ _))) k.le)

theorem incoming_two (p : 0 < τ) (a : OnFine U f) (b : OnFine V g) :
    Tight (fun i => U i ∪ V i) (fun i => D₂ (s i).incoming 0 (f i) (g i)) := by
  have k := (fine_frame l (fun i => (s i).M)).two
    (H := fun i => D₂ (s i).incoming 0) (S := fun _ => ∅) a.est a.hit b.est b.hit (by
      intro J u x y
      apply (basis_two (s ∘ u) p x y).shrink
      rintro j v (r|r|r)
      · exact Or.inl r
      · exact Or.inr r
      · exact r.elim)
  simpa only [Set.union_empty] using k

lemma incoming_points (d : AllStages l τ 3)
    (b : ∀ i, Fin 3 → AngleSlot (fine l (s i).M)) :
    Tight (fun i => Set.range fun j => siteOf l (s i).M (b i j))
      (fun i => Mixed.derivative (s i).β (s i).F (b i)) := by
  obtain ⟨δ,K,p,k,h⟩ := d
  refine ⟨δ/3,K,by positivity,k,fun i => ?_⟩
  refine (h (s i).prev (b i)).trans (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (pay_rate δ p ?_)) k)
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨a,rfl⟩ _ ⟨c,rfl⟩
  exact (SelectedStep.metric_le _ _).trans (separation _ a c)

theorem incoming_three (d : AllStages l τ 3)
    (a : OnFine U f) (b : OnFine V g) (c : OnFine W h) :
    Tight (fun i => U i ∪ (V i ∪ W i)) (fun i => D₃ (s i).incoming 0 (f i) (g i) (h i)) := by
  have k := (fine_frame l (fun i => (s i).M)).three
    (H := fun i => D₃ (s i).incoming 0) (S := fun _ => ∅)
    a.est a.hit b.est b.hit c.est c.hit (by
      intro J u x y z
      have q := incoming_points (s ∘ u) d (fun j => ![x j,y j,z j])
      simp only [Mixed.derivative,iteratedFDeriv_succ_apply_right] at q
      apply q.shrink
      rintro j w (e|e|e|e)
      · exact ⟨0,e.symm⟩
      · exact ⟨1,e.symm⟩
      · exact ⟨2,e.symm⟩
      · exact e.elim)
  simpa only [Set.union_empty] using k

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
