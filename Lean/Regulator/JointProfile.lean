import MismatchKernel
import ProfileKernel
/-! Localized physical directions. Each set of marks is nonempty,
including when it represents two external inserts. -/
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

structure InChart (U : ∀ i, Set (Scaled l (m i))) (u : ∀ i, JointPoint l (m i)) : Prop where
  hit : ∀ i, (U i).Nonempty
  est : Local U (fun i => marks l (m i)) (fun i => code l (m i) (u i))

structure OnFine (U : ∀ i, Set (Scaled l (m i))) (f : ∀ i, Vars (fine l (m i))) : Prop where
  hit : ∀ i, (U i).Nonempty
  est : Local U (fun i => siteOf l (m i)) f

lemma InChart.pull (g : InChart U u) (k : J → I) :
    InChart (fun j => U (k j)) (fun j => u (k j)) :=
  ⟨fun j => g.hit (k j),g.est.pull k⟩

lemma OnFine.pull {f : ∀ i, Vars (fine l (m i))} (g : OnFine U f) (k : J → I) :
    OnFine (fun j => U (k j)) (fun j => f (k j)) :=
  ⟨fun j => g.hit (k j),g.est.pull k⟩

lemma InChart.onFine (g : InChart U u) : OnFine U (fun i => fineInput l (m i) (u i)) := by
  refine ⟨g.hit,?_⟩
  obtain ⟨r,K,d,k,h⟩ := g.est.uniform
  intro J a y
  refine ⟨r,K,d,k,fun j => ?_⟩
  change |fill (u (a j)).2 (y j).1 (y j).2| ≤ _
  rw [fill]
  split
  · simp only [Pi.zero_apply,abs_zero]
    positivity
  · rename_i z
    exact h (a j) (.inl (⟨(y j).1,z⟩,(y j).2))

lemma mismatch_profile (e : ∀ i, Site (m i) × Axis) (v : ∀ i, Fin p → Letter l (m i)) :
    Tight (fun i => scene (marks l (m i)) (Slice.corner l (m i) (e i).1) (v i))
      (fun i => iteratedFDeriv ℝ p (cost l (e i)) 0 (fun j => atomAt l (m i) (v i j))) := by
  obtain ⟨K,k,a⟩ := mismatch_decay l p zero_lt_one
  exact ⟨1,K,zero_lt_one,k,fun i => a (e i) (v i)⟩

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
