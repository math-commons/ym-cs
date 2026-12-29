import ForwardEvidence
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

variable {H₀ t₃ T₃ : ℝ}
open Forest.Fold (weights amplitude surcharge)

variable {p₀ : Comparison.Budget} {D₃ B₀ F₀ : ℝ}

variable {C₀ c₀ t₀ P₀ γ r₀ ρ₀ : ℝ}
variable (plan : Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T')

/-- Thresholds at the last grid, chosen before the history length.
The bare depth uses compactness instead of a retained patch. -/
def LastReady (M : Shape) (k : ℤ) (C₀ D t₀ S₀ d₁ B₀ : ℝ) :=
  1 ≤ B₀ ∧
  d₁ ≤ t₀*B₀*S₀ - Forest.treePrice M B₀ C₀ 0 D ∧
  (Forest.far M S₀).rare (Laws.start M B₀ k) (Laws.start M B₀ k) d₁

lemma relax_rare {A b : ℝ} {J : Laws M} {W : Laws N} {f : Test M}
    (h : f.rare W J A) (e : b ≤ A) : f.rare W J b :=
  ⟨h.1.trans (Real.exp_le_exp.mpr (neg_le_neg e)),h.2.trans (Real.exp_le_exp.mpr (neg_le_neg e))⟩

theorem last_eventually (M : Shape) (k : ℤ) (C₀ D d₁ : ℝ)
    {S₀ : ℝ} (p : 0 < t₀) (q : 0 < S₀) :
    ∀ᶠ B : ℝ in atTop, LastReady M k C₀ D t₀ S₀ d₁ B := by
  obtain ⟨x,u⟩ := Forest.bare_tail M k q
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop x,
    eventually_ge_atTop (4*d₁/S₀),
    Forest.log_threshold (d₁+Forest.slope C₀ 0 D*Forest.count M)
      (mul_pos p q)] with B b a c e
  refine ⟨b,?_,relax_rare (u _ a _ (Forest.far_away M S₀)) ?_⟩
  · unfold Forest.treePrice
    linarith only [Real.log_nonneg b,e]
  · linarith only [(div_le_iff₀ q).mp c]

include plan in
theorem Schedule.terminal {S₀ d₁ : ℝ}
    (p : Forest.Prices c₀ D) (q : 0 < t₀)
    (h : LastReady v.grid k C₀ D t₀ S₀ d₁ v.coupling)
    (e : Schedule.every (BallTest C₀ c₀ t₀) plan) :
    (Forest.far v.grid S₀).rare (Laws.start N β₀ k) J₁ d₁ := by
  by_cases y : 0 < i
  · have g := plan.run.forget.realized.1
    have w := Laws.actual_positive N β₀ k
    have u := (plan.ball_pair e y).moments p h.1 g.run (Laws.initial _ _ _) w
    exact relax_rare (u.away w g.canonical.2.1 (mul_pos q (zero_lt_one.trans_le h.1)).le
      (Forest.far_away _ _)) h.2.1
  · cases plan with
    | start _ a f _ =>
      subst N β₀
      exact h.2.2
    | next => omega

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
