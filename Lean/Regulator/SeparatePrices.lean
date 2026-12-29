import NormalizedJet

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


namespace VacuumDensity
open Schur.Window Schur.Window.Density
variable {N : Shape} (D₁ : Schur.Cov N) (e f : Site N × Axis) (k : Axis)
    (u : AngleSlot N → ℝ) (hu : Box u)

open Assembly
variable {A₁ : Field N → ℝ} (old : Solved τ N β D₁ A₁)
    {K₃ K₄ Q : ℝ}

def All (l : ℕ+) (τ : ℝ) (d : ℕ) (hr : 0 ≤ r) (K : ℝ) :=
  ∀ {n : ℕ} {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
    Inputs.Stage l τ n (fine l M) β C A → Priced hr K d β A

def Uniform (l : ℕ+) (τ : ℝ) (d : ℕ) :=
  ∃ r K, ∃ h : 0 < r, 0 ≤ K ∧ All l τ d h.le K

lemma decrease {r' : ℝ} (h' : 0 ≤ r') (a : r' ≤ r) {F : Dens N} (z : pays hr K F) :
    pays h' K F := by
  intro x
  refine le_trans ?_ (z x)
  rw [cost,cost]
  refine (SpatialCost.converges _ _).tsum_le_tsum ?_ (SpatialCost.converges _ _)
  intro m
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right a Metric.diam_nonneg)) (norm_nonneg _)

theorem lower {r' : ℝ} (h' : 0 ≤ r') (a : r' ≤ r) {d : ℕ} (u : All l τ d hr K) :
    All l τ d h' K := by
  intro n M β C A h
  obtain ⟨F,f,g⟩ := u h
  exact ⟨F,decrease hr h' a f,g⟩

theorem uniform_quadratic {τ : ℝ} (ht : 0 < τ) :
    ∃ γ Q, 0 < γ ∧ 0 ≤ Q ∧ ∀ r, ∀ hr : 0 ≤ r, r ≤ γ →
    ∀ {N : Shape} {β : ℝ} {C : Schur.Cov N} {A : Field N → ℝ},
      Solved τ N β C A → pays hr Q (density C) := by
  obtain ⟨a,J,p,g,k⟩ := spatial_kernel ht
  refine ⟨a/2,price a J,half_pos p,?_,?_⟩
  · have z : 0 < 1 - Real.exp (-(a/2)/3) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    unfold price RootCount.price
    positivity
  intro r hr d N β C A old
  exact price_bound hr C p g (k (data old).1) d

theorem all_jets (l : ℕ+) {τ : ℝ} (ht : 0 < τ)
    (u : Uniform l τ 3) (v : Uniform l τ 4) :
    ∃ γ K, 0 < γ ∧ 0 ≤ K ∧ ∀ r, ∀ hr : 0 ≤ r, r ≤ γ →
      ∀ b, 0 < b → b ≤ 1 → Inputs.Jets l τ hr K b := by
  obtain ⟨α,Q,hα,p,d⟩ := uniform_quadratic ht
  obtain ⟨r₁,K₁,h₁,i,f⟩ := u
  obtain ⟨r₂,K₂,h₂,j,g⟩ := v
  refine ⟨min α (min r₁ r₂),Q+K₁+K₂,by positivity,by positivity,?_⟩
  intro r hr w b hb e n M β C A s
  obtain ⟨a,m⟩ := le_min_iff.mp w
  obtain ⟨y,z⟩ := le_min_iff.mp m
  have old := Inputs.solved s
  obtain ⟨V,q₁,q₂⟩ := lower h₁.le hr y f s
  obtain ⟨W,w₁,w₂⟩ := lower h₂.le hr z g s
  exact ⟨_,full_price hr C (d r hr a old) q₁ w₁ hb e,
    normalized_jet C old q₂ w₂ hb e⟩

end VacuumDensity
end Propagation
end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
