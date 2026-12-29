import EnergyForce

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

open YMCS.SeriesGradient
variable {I : Type} [Fintype I] (L : I → Series (Letter l M)) {ρ : ℝ}
  (u : Letter l M → ℝ) (hu : ∀ j, |u j| ≤ 1)


def AnchoredCost (hr : 0 ≤ r) (K : ℝ) (a : I → Scaled l M) :=
  ∀ i : Slot l M, (∑ j, Real.exp (-r * dist (loc i) (a j)) *
      cost (w (marks l M) (add_nonneg hr hr) {a j}) (L j)) ≤ K

theorem force_bound {a : I → Scaled l M} (d : AnchoredCost L hr K a) (ρ : ℝ) :
    Rows loc (marks l M) hr (|-(ρ/4)⁻¹ * ρ⁻¹| * K) (forcing L ρ) := by
  intro i
  rw [forcing,scaleCost]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have f := marked_price (.inl i) L (marks l M) hr a
  simp only [marks,Sum.elim_inl] at f
  exact f.trans (d i)

/-- A bound on the joint cost before solving, with the two radii
and the spatial rates fixed independently of the number of letters. -/
theorem uniform_energy (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ (r t : ℝ) (h : 0 < r), 0 < t ∧ t ≤ 1/2 ∧
    ∀ ρ K : ℝ, 0 < ρ → 0 ≤ K → ∃ v : ℝ, 0 < v ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Solved τ (fine l M) β C A → ∀ B : Branch l M β τ A,
    ∀ {σ : ℝ}, 0 < σ → σ ≤ v →
    ∀ {I : Type} [Fintype I] (L : I → Series (Letter l M)) (a : I → Scaled l M),
    Models L ρ β τ A → AnchoredCost L h.le K a →
    ∃ X, Chart B h.le σ (ρ/4) t X := by
  obtain ⟨r,t,h,p,d,g⟩ := uniform_stationary l ht
  refine ⟨r,t,h,p,d,?_⟩
  intro ρ K e k
  obtain ⟨v,u,b⟩ := g _ (mul_nonneg (abs_nonneg (-(ρ/4)⁻¹ * ρ⁻¹)) k)
  refine ⟨v,u,?_⟩
  intro N β C A old B σ s y I _ L a w z
  exact b old B (by positivity) s y (forcing L ρ) (represent_force L w e)
    (force_bound h.le L z ρ)


end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
