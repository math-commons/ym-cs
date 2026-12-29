import DeckBound
import DeckFeed
import TiltHistory
import TiltReturn
import DeckRead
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

variable {m' : ℕ+} {S₀ : Setup l τ k}
open Forest (count Reference Tall)

open Forest.Repeated


open YMCS.HighForm

/-- A chart on one torus. No comparison, group action or second
torus is part of this record. -/
structure ChartFor (τ t c ε δ η : ℝ) (A : Field (fine l M) → ℝ)
    (cen : Field M → Field (fine l M)) (J : Laws (fine l M))
    (W : Comparison.Window l M) : Prop where
  regular : J.Regular
  good : J.good
  reads : ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ c →
    ∃ P : Form (Slice.bare l M τ A (expPoint t u) (cen (expPoint t u))),
      Comparison.Identifies W P ε (δ/ε) ∧
      (∀ X ∈ Gibbs.box (Free l M) (δ/ε), Reenters t c (Comparison.displaced P ε X)) ∧
      ∀ j : Bool, ∀ {L : Type} {n : ℝ} (g : Conditioning.Cover (Free l M) L n),
        (∀ i k, g.d i k = dist (anchor l M i) (anchor l M k)) →
        Gibbs.Density g η (δ/ε) (physicalPacket P (weightOf j J) ε (δ/ε))

  returnMap : ChartReturn τ t c ε δ A cen
  signedFamily : ∀ j : LawIndex, ∀ {L : Type} {n : ℝ} (g : Conditioning.Cover (Free l M) L n),
    (∀ i k, g.d i k = dist (anchor l M i) (anchor l M k)) →
      ∃ H : AngleBox M c → ℂ, Continuous H ∧ ∀ u : AngleBox M c,
        ∀ P : Form (Slice.bare l M τ A (expPoint t u.val) (cen (expPoint t u.val))),
          YMCS.SignedCover.TiltDisk.Selected volume g η (δ/ε)
            (signedPacket P (component J j) ε (δ/ε)) (H u)

lemma ChartFor.signed {A : Field (fine l M) → ℝ} {cen : Field M → Field (fine l M)}
    {η : ℝ} (h : ChartFor τ t c ε δ η A cen J W₀) : ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ c →
    ∀ P : Form (Slice.bare l M τ A (expPoint t u) (cen (expPoint t u))),
      ∀ j : LawIndex, ∀ {L : Type} {n : ℝ} (g : Conditioning.Cover (Free l M) L n),
        (∀ i k, g.d i k = dist (anchor l M i) (anchor l M k)) →
        YMCS.SignedCover.TiltDisk.Certified volume g η (δ/ε)
          (signedPacket P (component J j) ε (δ/ε)) := by
  intro u hu P j L' n' g d
  obtain ⟨_,_,a⟩ := h.signedFamily j g d
  exact (a ⟨u,hu⟩ P).certified

variable {q₀ : ℝ} {G₀ : Dens (fine l M)}
  {E₁ : Branch l M β τ (candidate i t β A G₀)}

lemma last_record
    (plan : Axial.Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T') :
    test i v J₁ := by
  cases plan with
  | start _ _ _ tag => exact tag
  | next _ _ _ _ _ _ tag => exact tag

variable {I₀ : Laws (fine l M)}

theorem chart_for (pc : 0 < c) (cb : c < b)
    (ker : GoodKernel l q₀) (cov : Covers t q₀ b)
    (eq : s₂.r = s₁.r) (p : 0 ≤ T₀)
    (ready : TwoFields.Coarse.Ready s₂ (fixedAll s₁ k R K + T₀) T₁)
    (plan : Axial.Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts N β₀ k i
      ⟨fine l M,β,C,A,G₀⟩ I₀ J T)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (step : β*T₁.t^2 = (l.val:ℝ))
    (move₀ : Move s₁ s₂ R K t c T₁.t T₁.δ B E₁ W₀) :
    ChartFor τ t c T₁.t T₁.δ (rateOut s₂)
      (normalizedAction β (candidate i t β A G₀)) E₁.center J W₀ := by
  have w := plan.run.forget.identifies
  have tag := last_record plan
  refine ⟨w.2.1,w.2.2.1,?_,move₀.chartReturn T₁.tp pc,?_⟩
  · intro u hu
    obtain ⟨P⟩ := move₀.returns.forms _ hu
    have z := move₀.returns.cut _ hu P
    exact ⟨P,z.1,fun x hx => z.2 x ((box_balls x).mp hx),
      fun j {_ _} g h => paid_density pc cb ker cov eq p ready step w.2.1 w.2.2.1 tag bal hi
        move₀ j hu P g h⟩
  · intro j L' n' g dst
    exact paid_packet pc cb ker cov eq p ready step w.2.1 tag bal hi move₀ j g dst

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
