import TiltRegulator
import DeckRecord
import TriplePrices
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


variable {q₀ : ℝ} {G₀ : Dens (fine l M)}
  {E₁ : Branch l M β τ (candidate i t β A G₀)}

open YMCS.SignedCover.TiltDisk

/-- All three actual components with the same calibrated cutoff and
the same recorded history, including the signed component. -/
theorem paid_packet (pc : 0 < c) (cb : c < b)
    (ker : GoodKernel l q₀) (cov : Covers t q₀ b)
    (eq : s₂.r = s₁.r) (p : 0 ≤ T₀)
    (ready : TwoFields.Coarse.Ready s₂ (fixedAll s₁ k R K + T₀) T₁)
    (step : β*T₁.t^2 = (l.val:ℝ))
    (reg : J.Regular)
    (tag : Recorded t c b k book i ⟨fine l M,β,C,A,G₀⟩ J)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (move₀ : Move s₁ s₂ R K t c T₁.t T₁.δ B E₁ W₀)
    (i₀ : LawIndex)
    {L' : Type} {n' : ℝ} (geo : Conditioning.Cover (Free l M) L' n')
    (dst : ∀ i j, geo.d i j = dist (anchor l M i) (anchor l M j)) :
    ∃ H : AngleBox M c → ℂ, Continuous H ∧ ∀ x : AngleBox M c, ∀ W : CoreForm E₁ t x.val,
      Selected volume geo (rateOut s₂) (T₁.δ/T₁.t)
        (signedPacket W (component J i₀) T₁.t (T₁.δ/T₁.t)) (H x) := by
  letI : LinearOrder (Free l M) := LinearOrder.lift' (Fintype.equivFin _)
    (Fintype.equivFin _).injective
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,core,gate,cover,margin,cap,
     rep,spec,pos,feed,st⟩ := move₀.data
  obtain ⟨x,e,h⟩ := paid_record tag bal hi
  have w := expanded_germ gate pc e pr i₀
  obtain ⟨live,_,density⟩ := w
  obtain ⟨⟨fit,_⟩,D',inv⟩ := h i₀
  let F := x i₀
  have hb : 0 < β := pos_of_mul_pos_left (step.symm ▸ (show 0 < (l.val:ℝ) by positivity))
    (sq_nonneg _)
  obtain ⟨G₁,a₁,_⟩ := feed.2 (leftLevel k i₀)
  obtain ⟨G₂,a₂,_⟩ := feed.2 (rightLevel k i₀)
  obtain ⟨G₃,a₃,_⟩ := feed.2 0
  have r := joint_cost eq a₁ a₂ a₃ p fit
  have le : Combined.fixed s₁ (leftLevel k i₀) (rightLevel k i₀) R K ≤ fixedAll s₁ k R K :=
    Combined.below (fun i => Combined.fixed s₁ (leftLevel k i) (rightLevel k i) R K) i₀
  have y : TwoFields.Anchors s₂ (TwoFields.corners l M) (fixedAll s₁ k R K+T₀)
      (joined G₁ G₂ G₃ + TwoFields.inserted F _) :=
    ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
  rw [join_once] at y
  have w := rest_pair hb T₁.tp step gate rep density (a₁.feed F D' feed.1 inv)
    (a₂.feed F D' feed.1 inv) (a₃.feed F D' feed.1 inv) y
  exact signed_source gate cover core rep pr spec pos ker cov st (Forest.component_admitted reg i₀) live w
    (cap.trans_lt (mul_lt_mul_of_pos_right cb (positive_high s₂))) y ready geo dst
    margin cb

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
