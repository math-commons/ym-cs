import CapTuning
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

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}


variable {I₂ J₂ : Laws (z₀ n).grid} {T₂ : Profile (z₀ n).grid} {K₁ d₁ d₃ : ℝ}
theorem terminal_rare
    (prices : book.Balanced s₂ t L₀ T₀ n)
    (sharp : Sharp l book C₂ C₃ n) (p₃ : 0 ≤ C₃)
    (seq : ∀ i < n, RowStep l (z₀ i) (z₀ (i+1)))
    (res : Reserve t a b c r s₂ ε) (ha : a ≤ 1) (ad : a < d)
    (plan : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts
      (z₀ 0).grid (z₀ 0).coupling k n (z₀ n) I₂ J₂ T₂)
    (loc : Schedule.every (Localized t a b d k book) plan)
    (en : Schedule.every (Energy C₃ r t s₂.r) plan)
    (cap : Cap (z₀ n).grid k T₀ r t s₂.r S₀)
    (p : Periods C₃ r t s₂.r H₀ (z₀ n).grid)
    (payoff : Tunable p₀ l (z₀ n).grid (Forest.Fold.responseCost C₃ r (t/2) s₂.r)
      (rateCost l C₂ C₃) H₀ t₃ T₃ d₃ (z₀ n).coupling)
    (rooms : RoomAt p₀ (z₀ n).coupling (H+1) K₁ d₁)
    (tests : Schedule.tails d₃ t₃ T₃ plan)
    (h₁ : ∀ V : Field (z₀ n).grid, energy V ≤ S₀ → |Real.log ‖determinant k V‖| ≤ H)
    (h₂ : ∀ V : Field (z₀ n).grid,
      Forest.Fold.responseCost C₃ r (t/2) s₂.r * energy V + H₀ ≤ K₁)
    (rare : (Forest.far (z₀ n).grid S₀).rare (original z₀ k) J₂ d₁) :
    Paid (original z₀ k) J₂ (H+1) := by
  rw [← payoff.rare] at tests
  have h := pay plan p₃ payoff.admissible le_rfl payoff.volume p en tests
  have f : Fits p₀ l C₂ C₃ z₀ n :=
    ⟨payoff.growth,payoff.fee.ge,payoff.volume,payoff.large⟩
  have g := propagate seq sharp prices res.live res.strict plan f le_rfl h
  obtain ⟨⟨ζ,u⟩,z,rel,id⟩ := on_live prices le_rfl res ha ad
    plan.run.forget.identifies.2.1 (g.physical.run.pairs g.good).1
    (paired_domination g.physical.run) (plan.last loc) cap h₁
  exact paid g rel id u payoff.size (terminal_centered (plan.last en) p)
    h₂ rare rooms.outside rooms.saved rooms.missing rooms.small

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
