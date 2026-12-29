import TileStencil
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Smoothing.MatrixData
open scoped Matrix.Norms.L2Operator
variable {R₀ c : ℝ} {u₁ v₁ a : ℝ} {D₀ R J : ℝ} {h : 0 < r} {ha : 0 < a}
  {G : Dens (fine l M)} {F : Dens M}
variable {N : Shape} {C₀ : Schur.Cov N} {A₀ : Field N → ℝ} {F₀ : Dens N}
  {n : ℕ} {s L W : ℝ}

/-- Uniform lower Wilson comparison for the actual normalized action.
Only the linear estimate on the reached stages is needed for smoothing. -/
theorem stationary_lower (hl : 2 ≤ l.val) (ht : 0 < τ)
    (core : CommonCore l τ h ha D K R D₀ δ J ρ t s L y m H W q)
    (o : 0 ≤ R₀) (p : 0 ≤ c) (k : c ≤ 1/8) (sm : Smooth l τ R₀ c) :
    ∃ u z : ℝ, 0 < u ∧ 0 < z ∧
    ∀ {N : Shape} {β : ℝ} {C₀ : Schur.Cov N} {A₀ : Field N → ℝ} {F₀ : Dens N} {n},
      Route l τ h ha D K R D₀ δ J ρ t n N β C₀ A₀ F₀ →
      ∀ V, Small u V → z*energy V ≤ normalizedAction β (candidate n t β A₀ F₀) V := by
  obtain ⟨b,i,path⟩ := build_path hl ht core o p k sm
  obtain ⟨d,z,v,j,g⟩ := path_lower hl ht (Squares.actual_error l)
  obtain ⟨u,e,f⟩ := from_link (lt_min i v)
  refine ⟨u,z,e,j,?_⟩
  intro N β C₀ A₀ F₀ n z₀ V x
  obtain ⟨r₀,w,_⟩ := f x
  have v₀ := g r₀.le (min_le_right _ _) (path z₀ (lt_min i v) (min_le_left _ _) r₀.le)
  rw [w] at v₀
  exact v₀

end
end YMCS.Torus.Vacuum.Slice.Continuation
