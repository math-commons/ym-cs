import EquippedHistory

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


/-- Only the tests on the reference problems and their actual germ
identities remain in the history. The initial action, Hessian inverse,
displacement comparison, inherited force and full tail induction are
uniform in volume and the number of integrations. -/
theorem classical_radius (l : ℕ+) (hl : 2 ≤ l.val) {τ : ℝ} (ht : 0 < τ) :
    ∃ (r D : ℝ) (h : 0 < r), 0 ≤ D ∧ Inverses l τ r D ∧
    ∀ R D₀ δ : ℝ, 1 ≤ R → 0 ≤ D₀ → 0 < δ →
    ∃ K ρ₀ : ℝ, 0 < K ∧ 0 < ρ₀ ∧ ∀ ρ t, 0 < ρ → ρ ≤ ρ₀ → 0 < t → t ≤ ρ →
      ∀ {n : ℕ} {M : Shape} {β : ℝ} {A : Field M → ℝ},
      Equipped l τ h D R D₀ δ ρ t n M β A → ∃ G, Carries h K ρ t β A G := by
  obtain ⟨r,D,h,k,f⟩ := common_inverse l ht
  refine ⟨r,D,h,k,f,?_⟩
  intro R D₀ δ p a q
  obtain ⟨b,H,w,y⟩ := start_uniform h
  let K := max H (2*(3*R))
  have t := ClassicalTail.tune (by linarith : 0 < 3*R) a (le_max_right H (2*(3*R)))
  obtain ⟨v,e,g⟩ := Metric.mem_nhdsWithin_iff.mp t
  have m : 0 < R := by linarith
  have x : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨K,min (min b 1) (min (v/2) (δ/2/R)),x,by positivity,?_⟩
  intro ρ t s u tiny v₁ n N β A d
  obtain ⟨j,i⟩ := le_min_iff.mp u
  obtain ⟨j₁,j₂⟩ := le_min_iff.mp j
  obtain ⟨i₁,i₂⟩ := le_min_iff.mp i
  have z : Ready (3*R) D₀ K ρ := g ⟨by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_pos s]
    linarith,s⟩
  refine across h hl f tiny ?_ z j₂
    (by rw [mul_comm]; exact (le_div_iff₀ m).mp i₂) d
  intro M₁ β₁ p₁
  obtain ⟨G,e₁,b₁⟩ := y K (le_max_left _ _) t tiny (v₁.trans j₁) M₁ β₁ p₁
  exact ⟨G,e₁,fun i => (b₁ i).trans (by gcongr)⟩

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
