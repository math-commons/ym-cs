import WilsonLattice
/-!
# The unconditional intrinsic estimate at strictly positive physical loop sizes
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial RegularCover
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}


open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Stable
open Forest.Fold (roomier)
variable {ξ Z μ₁ H₁ r₀ t₀ : ℝ} {Y : Axis → Series Smoothing.Index}
    (ht : 0 < τ) (w₀ : WallDisk a Y) (z₁ : 0 ≤ Z)
    (space : StageRange l τ Z μ₁ a r₀ t₀) (x₀ : ξ ≤ 1/4)
    (h₁ : Offered l τ Z μ₁ H₁) {S : LadderScheme l τ k} {X : Companion}
    (f : X.ready S.setup.s₁ S.setup.s₂ S.setup.t a ξ r₀ t₀)
    (range : MarkedRange S X)


variable {B₀ H₂ β H₃ : ℝ}
    (room : Slot.Funds S.setup Z μ₁ H₂)
    (rt : rateOut S.setup.s₂ ≤ r₀)
    (env : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) B₀
      (Slot.budget S.setup H₁ H₂))



variable {h : ℕ} {r η H₄ d₀ S₀ d₁ F₀ : ℝ} {bgt : Comparison.Budget}

open Slot.PairSum
variable {I₀ : ℕ} {d : ℕ+} {θ : ℝ}
    (w : WindowSetup S X ξ Z μ₁ H₁ H₂ η I₀ d)
    (m : CommonHistory S X M ξ Z μ₁ H₁ H₃ D β η n)


lemma fraction {A : ℝ} (p : 0 < A) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ x : ℝ, 0 ≤ x → x ≤ t → 1/4 + A*x^2 ≤ 1/2 := by
  refine ⟨min 1 ((1/4)/A),by positivity,min_le_left _ _,?_⟩
  intro x k h
  obtain ⟨s,y⟩ := le_min_iff.mp h
  have z : x^2 ≤ x := by rw [sq]; exact mul_le_of_le_one_right k s
  have a := (mul_le_mul_of_nonneg_left z p.le).trans ((le_div_iff₀' p).mp y)
  linarith only [a]

include w in
theorem WindowSetup.raw :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ P : ℝ, ∀ᶠ h : ℕ in atTop, ∀ M : Shape, roomier M (2*h) →
      Forest.count M ≤ P*((2*h:ℕ):ℝ)^3 →
      ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ᶠ β : ℝ in atTop,
      ∀ n : ℕ, 0 < n → I₀ ≤ n → ∀ a : ℕ, 0 < a → sideRatio l h n a ≤ t →
        Raw (lattice l M n) (β * l.val ^ n) k a θ := by
  obtain ⟨A,pos,all⟩ := w.period
  obtain ⟨t,v,n,c⟩ := fraction pos
  refine ⟨t,v,n,?_⟩
  intro P
  filter_upwards [all P] with h u
  intro M g b θ j k
  obtain ⟨_,_,_,f⟩ := u M g b
  filter_upwards [f (1/4) (by norm_num) θ j k] with β v
  intro n s y a e d
  obtain ⟨m,z⟩ := v n s y
  exact m.raw a e z (c _ (by unfold sideRatio; positivity) d)

#print axioms fraction
#print axioms WindowSetup.raw
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
