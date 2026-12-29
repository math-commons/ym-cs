import HistoryRoom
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

open TwoFields.Coarse (rawHigh highPrice trimRows)

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

variable {z₀ : ℕ → Level} {book : Ledger z₀} {C₂ C₃ a : ℝ}
  {i j₀ : ℕ} {I₁ J₁ : Laws v.grid} {T' : Profile v.grid}

variable {bgt : Comparison.Budget}

variable {c : ℝ}

open Forest.Fold (roomier)
variable {test : RecordTest} {m₀ : ℕ}

open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {m₂ : ℕ} {r₀ c₀ t₀ η ρ₁ y₁ B₀ C₀ R₀ L₁ r₁ : ℝ}

/-- Both deterministic tests, on the same histories. The last price
can be increased for a simultaneous estimate on bare reference tori. -/
def HistoryTests (s₁ s₂ : Scale l 1 1) (R K t a b c d ε τ L T : ℝ) (k : ℤ)
    (n : ℕ) (z : ℕ → Level) (m₀ : ℕ) (r₀ C₀ c₀ t₀ : ℝ) :=
  Forest.Tall m₀ (z n).grid →
    ∀ (book : Ledger z) (I J : Laws (z n).grid) (T' : Profile (z n).grid)
      (plan : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ (fun _ => ε)
        (z 0).grid (z 0).coupling k n (z n) I J T'),
    book.Balanced s₂ t L T n →
    Schedule.every (Localized t a b d k book) plan →
    Schedule.admits r₀ r₀ plan ∧ ∀ C ≥ C₀, Schedule.every (BallTest C c₀ t₀) plan

def TestedIteration (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a b c r d ε L T C₂ C₃ : ℝ)
    (m₀ : ℕ) (r₀ C₀ c₀ t₀ B₀ : ℝ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < t ∧ a < d ∧ d < 1 ∧
    2 ≤ m₀ ∧ 0 < r₀ ∧ 0 ≤ C₀ ∧ 0 < c₀ ∧ 0 < t₀ ∧ t₀+2*c₀^2 ≤ 1 ∧ 1 ≤ B₀ ∧
    Reserve t a b c r s₂ ε ∧
    ∀ (n : ℕ) (M : Shape) (β : ℝ), B₀ ≤ β →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      EnergyRun s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n z W (fun _ => ε) ∧
      HistoryTests s₁ s₂ R K t a b c d ε τ L T k n z m₀ r₀ C₀ c₀ t₀

def SmallResponse (l : ℕ+) (τ : ℝ) :=
  ∃ r c, 0 ≤ r ∧ 0 ≤ c ∧ c ≤ 1/8 ∧ Smooth l τ r c

theorem lower_test
    (core : CommonCore l τ h ha D K R D₀ δ₀ J₀ ρ t σ L₁ y m H R₀ q)
    (hl : 2 ≤ l.val) (ht : 0 < τ) (j : SmallResponse l τ) :
    ∃ η c₀ t₀ : ℝ, 0 < η ∧ 0 < c₀ ∧ 0 < t₀ ∧ t₀+2*c₀^2 ≤ 1 ∧
    ∀ {b : ℝ}, Inside t b η → ∀ {i v},
      Level.reached l τ h ha D K R D₀ δ₀ J₀ ρ t i v →
      LevelLower t b (t₀+2*c₀^2) i v := by
  obtain ⟨r₁,s₀,o,p,k₀,sm⟩ := j
  obtain ⟨u,z,h₀,v₀,e⟩ := stationary_lower hl ht core o p k₀ sm
  obtain ⟨c₀,t₀,hc,h₁,b₀,t₁⟩ := curvature_room v₀
  refine ⟨u,c₀,t₀,h₀,hc,h₁,t₁,?_⟩
  intro b m i v prev V small
  exact (mul_le_mul_of_nonneg_right b₀ (energy_nonneg V)).trans (e prev V (m small))

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
