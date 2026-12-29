import RecordedRun
import IntegrationGeometry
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


def Follows (test : RecordTest) (t d₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level)
    (x : YMCS.AnalyticHistory.Family v.grid) :=
  ∀ (J : Laws v.grid), PatchLive J.a t d₀ →
    ∀ c, c ≠ 0 → DensityGerm v.action J.a k c t x → test n v J

def Recovered (test : RecordTest) (s₁ s₂ : Scale l m₁ H₁) (R K t b d₀ τ : ℝ) (cuts : ℕ → ℝ)
    (N : Shape) (β₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level) (x : YMCS.AnalyticHistory.Family v.grid) :=
  ∃ I J T, RecordedRun test s₁ s₂ R K t b τ cuts N β₀ k n v I J T ∧
    PatchLive J.a t d₀ ∧ ∃ c, c ≠ 0 ∧ DensityGerm v.action J.a k c t x

variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)

include geo in
theorem initial_recovery (f : v.wilson) (cuts : ℕ → ℝ) {test : RecordTest}
    (prove : Follows test t d₀ k 0 v 0) :
    Recovered test s₁ s₂ R K t b d₀ τ cuts v.grid v.coupling k 0 v 0 := by
  suffices g : DensityGerm v.action (Laws.start v.grid v.coupling k).a k 1 t 0 from
    ⟨_,_,_,.start _ rfl rfl (prove _ geo.start 1 one_ne_zero g),geo.start,1,one_ne_zero,g⟩
  filter_upwards [Link.inside (M := v.grid) (t/2)] with U hv
  change density v.coupling k U = _
  rw [f.2.2]
  simp [density,gauge,sumAt,← Scalar.read _ _ hv,Complex.ofReal_exp,Complex.ofReal_neg]

def Advances (s₁ s₂ : Scale l m₁ H₁) (R K t b d₀ τ : ℝ) (cuts : ℕ → ℝ)
    (k : ℤ) (n : ℕ) (L₀ T₀ : ℝ) {v w : Level} (U' : Sub v w) (g : Rule v w) :=
  ∀ x x', YMCS.AnalyticHistory.fits s₂.disk.data.pos x T₀ →
    Accounts s₂.disk.data.pos (t/2) L₀ U' x (g x) x' →
    ∀ {N β₀} {test : RecordTest}, Recovered test s₁ s₂ R K t b d₀ τ cuts N β₀ k n v x →
    Follows test t d₀ k (n+1) w x' →
    Recovered test s₁ s₂ R K t b d₀ τ cuts N β₀ k (n+1) w x'

lemma temperature_sq (l : ℕ+) (a : 0 < β)
    (f : T₁.t = (Real.sqrt (β / l.val))⁻¹) : β*T₁.t^2 = l.val := by
  rw [f,inv_pow,Real.sq_sqrt (by positivity)]
  field_simp

end
end YMCS.Torus.Vacuum.Slice.Continuation
