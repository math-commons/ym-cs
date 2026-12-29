import LevelMomentChoose
import LevelCenterBudget
/-!
# Reserve stiffness and the entire small-link ball at every grid point
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

def Ready (g : Grid D₀ θ k l.val) (h η : ℝ) (p₀ : PhaseConstants) :=
  ∀ j, BallReady (betaAt g.scheme j) h ∧ (k:ℝ) ≤ betaAt g.scheme j ∧
    p₀.C*k ≤ η * betaAt g.scheme j

theorem ComparisonRates.ready (v₀ : ComparisonRates P h ρ J η p₀) (hh : 0 < h) :
    ∃ e, 0 < e ∧ ∀ θ, 0 < θ → θ ≤ e → ∀ D, ∀ᶠ k : ℕ in atTop,
      ∀ g : Grid D θ k l.val, Ready g h η p₀ := by
  obtain ⟨e,he,b₁⟩ := p₀.band
  have hC := p₀.error
  have hη := v₀.reserve
  obtain ⟨a₀,m₀⟩ := eventually_atTop.1 (eventual_ball hh)
  refine ⟨min e (η/((p₀.C+1)*π)),lt_min he (by positivity),?_⟩
  intro θ hθ y D
  obtain ⟨w₁,w₂⟩ := le_min_iff.mp y
  have rate : p₀.C * (π*θ) ≤ η := by
    linarith only [(le_div_iff₀ (by positivity : 0 < (p₀.C+1)*π)).mp w₂,
      show 0 < π*θ by positivity]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop a₀)] with k hk
  intro g j
  have hb := ((b₁ θ hθ w₁).at_grid g j).2.1
  refine ⟨m₀ _ (le_trans hk hb),hb,?_⟩
  have u : (k:ℝ) ≤ (k:ℝ) * (l.val:ℝ)^j :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by exact_mod_cast l.prop))
  refine (mul_le_mul_of_nonneg_left (u.trans (fraction g j)) hC).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right rate (positive g.scheme j).le

#print axioms ComparisonRates.ready

end YMCS.Level.PureGuard
