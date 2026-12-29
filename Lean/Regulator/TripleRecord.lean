import TripleGeometry
import PairEarned
/-! A single recorded history, with a common positive multiplier
and three independently computed complex scalar increments. -/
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

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

abbrev Rows (M : Shape) := LawIndex → YMCS.AnalyticHistory.Family M

def HasRows (t d₀ : ℝ) (k : ℤ) (v : Level) (x : Rows v.grid)
    (c : LawIndex → ℂ) (J : Laws v.grid) :=
  ∀ i, PatchLive (component J i) t d₀ ∧ c i ≠ 0 ∧
    GermPair v.action (component J i) (leftLevel k i) (rightLevel k i) (c i) t (x i)

def Realizes (test : RecordTest) (s₁ s₂ : Scale l m₁ H₁) (R K t b d₀ τ : ℝ)
    (cuts : ℕ → ℝ) (N : Shape) (β₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level)
    (x : Rows v.grid) (c : LawIndex → ℂ) :=
  ∃ I J T, RecordedRun test s₁ s₂ R K t b τ cuts N β₀ k n v I J T ∧
    HasRows t d₀ k v x c J

def Reports (test : RecordTest) (t d₀ : ℝ) (k : ℤ) (n : ℕ) (v : Level)
    (x : Rows v.grid) (c : LawIndex → ℂ) :=
  ∀ J, HasRows t d₀ k v x c J → test n v J

lemma start_triple (init : Initial k t d₀) (f : v.wilson) (cuts : ℕ → ℝ)
    {test : RecordTest} (prove : Reports test t d₀ k 0 v 0 1) :
    Realizes test s₁ s₂ R K t b d₀ τ cuts v.grid v.coupling k 0 v 0 1 := by
  suffices a : HasRows t d₀ k v 0 1 (Laws.start v.grid v.coupling k) from
    ⟨_,_,_,.start _ rfl rfl (prove _ a),a⟩
  intro i
  refine ⟨init i,one_ne_zero,?_⟩
  filter_upwards [Link.inside (M := v.grid) (t/2)] with U hv
  rw [initial_product,f.2.2]
  simp [gauge,sumAt,← Scalar.read _ _ hv,Complex.ofReal_exp,Complex.ofReal_neg]

def increment (W : YMCS.AnalyticHistory.Map M N)
    (g : YMCS.AnalyticHistory.Family M → Addition N) (x : YMCS.AnalyticHistory.Family M) :=
  dropped W x + (g x).removed

def advance (r : ℝ) (c z : ℂ) := (r:ℂ) * c * Complex.exp z

def Together (s₁ s₂ : Scale l m₁ H₁) (R K t b d₀ τ : ℝ) (cuts : ℕ → ℝ)
    (k : ℤ) (n : ℕ) (L₀ T₀ : ℝ) {v w : Level} (W : Sub v w) (g : LawIndex → Rule v w)
    (f : ℝ) :=
  ∀ (x : Rows v.grid) (x' : Rows w.grid),
    (∀ i, YMCS.AnalyticHistory.fits s₂.disk.data.pos (x i) T₀) →
    (∀ i, Accounts s₂.disk.data.pos (t/2) L₀ W (x i) (g i (x i)) (x' i)) →
    ∀ {N β₀} {test : RecordTest} {c : LawIndex → ℂ},
    Realizes test s₁ s₂ R K t b d₀ τ cuts N β₀ k n v x c →
    let c' := fun i => advance f (c i) (increment W (g i) (x i))
    Reports test t d₀ k (n+1) w x' c' →
    Realizes test s₁ s₂ R K t b d₀ τ cuts N β₀ k (n+1) w x' c'

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
