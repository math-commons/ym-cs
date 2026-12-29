import OrbitAdvance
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

variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
variable {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ : ℝ}

variable (av : AvailableOn s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ b y)
    (ht : 0 < τ)


def Through (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart) (τ : ℝ) (h : 0 < r)
    (D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ b y : ℝ) :=
  ∀ n, ∀ (z : ℕ → Level) (S W : ∀ i, Sub (z i) (z (i+1))),
    Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z →
    (∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
      (z i) (z (i+1)) (S i) (W i)) →
    ∀ cuts : ℕ → ℝ, (∀ i < n, 0 < cuts i ∧ cuts i ≤ y) →
    ∀ k : ℤ, Completed s₁ s₂ R K t b τ cuts (z 0).grid (z 0).coupling k n (z n)

include av ht in
theorem through (A₀ : Frame.Chart) :
    Through s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ b y := by
  intro n z S W pref cp cuts bound k
  suffices ∀ i ≤ n, Completed s₁ s₂ R K t b τ cuts (z 0).grid (z 0).coupling k i (z i)
    from this n le_rfl
  intro i
  induction i with
  | zero => exact fun _ => ⟨_,_,_,.start _ rfl rfl⟩
  | succ i ih =>
    intro hi
    have g := Nat.le_of_succ_le hi
    exact coupled_step av ht (pref.2.1 i g) (pref.2.1 (i+1) hi)
      (cp i hi) (bound i hi).1 (bound i hi).2 (ih g)

/-- The fraction b, cutoff y and both analytic scales precede the
depth, periods, cuts and integer level. This is conditional on the
classical prefix and its coupled series data. -/
theorem uniform_orbits (s₁ s₂ : Scale l m₁ H₁) (A₀ : Frame.Chart)
    (h : 0 < r) (hl : 2 ≤ l.val) (ht : 0 < τ)
    (tune : Tuned R D₀ K ρ δ₀) (gate : Gate t) (D J₀ μ Λ D₁ D₂ θ : ℝ) :
    ∃ b y, 0 < b ∧ b < 1 ∧ 0 < y ∧
      Through s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ b y := by
  obtain ⟨b,y,p,a,e,w⟩ := all_windows s₁ s₂ h hl ht tune gate D J₀ μ Λ D₁ D₂ θ
  exact ⟨b,y,p,a,e,through w ht A₀⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
