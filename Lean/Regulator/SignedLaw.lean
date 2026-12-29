import InnerAngularBall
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
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}


/-- The retained history is physical on the stated closed ball.
Only the signed component is asserted to have a common logarithm.
The other two components enter the exact cut and its complement. -/
def SignedAt (s₁ s₂ : Scale l m₁ H₁) (R K t b d q τ : ℝ)
    (cuts : ℕ → ℝ) (N : Shape) (β₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level)
    (x : YMCS.AnalyticHistory.Family v.grid) :=
  ∃ I J T, OrbitRun s₁ s₂ R K t b τ cuts N β₀ k n v I J T ∧
    J.Regular ∧ J.good ∧ (I.sub J).good ∧
    (∫ V, I.a V ∂prior v.grid) = YMCS.Torus.Z N β₀ k ∧
    (∀ V, Small q V → J.a V ≠ 0 ∧ ∀ i, T.val i V = component J i V) ∧
    PatchLive J.a t d ∧ ∃ c : ℂ, c ≠ 0 ∧
      ∀ u, ‖u‖ ≤ b → J.a (expPoint t u) =
        c * Complex.exp (-(candidate n t v.coupling v.action v.rows (expPoint t u):ℂ) +
          sumAt x u) * determinant k (expPoint t u)

theorem Described.signed {test : RecordTest} {x : YMCS.AnalyticHistory.Family v.grid}
    (p : Inscribed t b q) (a : b < d)
    (u : Described test s₁ s₂ R K t b d τ cuts N β₀ k n v x) :
    SignedAt s₁ s₂ R K t b d q τ cuts N β₀ k n v x := by
  obtain ⟨I,J,T,o,g,j⟩ := u
  obtain ⟨e,c,d,h,m⟩ := o.forget.identifies
  refine ⟨_,_,_,o.forget,c,d,h,m,?_,g,j⟩
  intro V s
  obtain ⟨w,k,rfl⟩ := p s
  exact ⟨g.2 _ (k.trans_lt a),fun i => (e _ ⟨w,by simpa using k,rfl⟩ i).symm⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
