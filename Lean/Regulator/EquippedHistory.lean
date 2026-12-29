import ReferenceStep

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)


def Inverses (l : ℕ+) (τ r D : ℝ) :=
  ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → Branch l M β τ A →
    ∃ H : Form (bare l M τ (normalizedAction β A) 1 1),
      Moment (anchor l M) (inverse H) r D

lemma common_inverse (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ r D, 0 < r ∧ 0 ≤ D ∧ Inverses l τ r D := by
  obtain ⟨_,_,r,J,_,_,h,e⟩ := actual_rows l ht
  refine ⟨r,J*J,h,mul_self_nonneg _,?_⟩
  intro N β C A old B
  obtain ⟨H,_,g,_⟩ := e old B
  exact ⟨H,inverse_moment H h g⟩

/-- This is local data on each raw Wilson branch. A chart is asked
only for the incoming polynomial part and the smoothing rotation.
There is no cost hypothesis about the incoming tail. -/
inductive Equipped (l : ℕ+) (τ : ℝ) (h : 0 < r) (D R D₀ δ ρ t : ℝ) :
    ℕ → (M : Shape) → ℝ → (Field M → ℝ) → Prop where
  | first (M : Shape) {β : ℝ} (p : 0 < β) :
      Equipped l τ h D R D₀ δ ρ t 0 M β (fun U => β * Torus.energy U)
  | next {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}
      {n : ℕ} (past : Equipped l τ h D R D₀ δ ρ t n (fine l M) β A)
      (old : Solved τ (fine l M) β C A) (B : Branch l M β τ A)
      (test : ∀ (H : Form (bare l M τ (normalizedAction β A) 1 1)),
        Moment (anchor l M) (inverse H) r D →
        ∀ G, Describes t β A G → Charts H B G h D R D₀ δ ρ t) :
      Equipped l τ h D R D₀ δ ρ t (n+1) M (β/l.val) B.output

variable {D₀ : ℝ}
theorem across (hl : 2 ≤ l.val) (iv : Inverses l τ r D)
    (tiny : 0 < t) (first : ∀ (M : Shape) (β : ℝ), 0 < β →
      ∃ G, Carries h K ρ t β (fun U : Field M => β * Torus.energy U) G)
    (z : Ready (3*R) D₀ K ρ) (u : ρ ≤ 1) (y : R*ρ ≤ δ/2)
    {n : ℕ} {F : Field M → ℝ} (p : Equipped l τ h D R D₀ δ ρ t n M β F) :
    ∃ G, Carries h K ρ t β F G := by
  induction p with
  | first N w => exact first N _ w
  | next past old B test ih =>
    obtain ⟨G,a⟩ := ih
    obtain ⟨H,v⟩ := iv old B
    obtain ⟨P,X,Z,_,e⟩ := transfer B h G old H v le_rfl hl tiny z u y a (test H v G a.1)
    exact ⟨_,e⟩

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
