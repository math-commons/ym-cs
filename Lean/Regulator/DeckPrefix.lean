import DeckUniform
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


/-- Uniform choices on a single prefix, with the indicated order
of quantifiers. No positive comparison is part of this hypothesis. -/
structure PrefixBounds (s₁ s₂ : Scale l m₁ H₁) (τ t b c R K δ r D T₀ : ℝ) (k : ℤ)
    (n : ℕ) (z : ℕ → Level) : Prop where
  init : (z 0).wilson
  live : 0 < c
  strict : c < b
  kernel : ∃ q, GoodKernel l q ∧ Covers t q b
  same : s₂.r = s₁.r
  spectrum : ∀ j < n, LinkCosts s₁ s₂ τ t c R K r D (z j) (z (j+1)).grid
  params : ∀ j < n, ∃ P, TwoFields.Coarse.Ready s₂ (fixedAll s₁ k R K + T₀) P ∧
    P.t = temperature (z (j+1)) ∧ P.δ = δ
  classicalCost : ∀ i ≤ n, 0 < i → ∀ a : Site (z i).grid, ‖(z i).rows a‖ ≤ D

lemma equal_heat (p : 0 < ε) (w : β*ε^2 = (l.val:ℝ))
    (e : T₁.t = (Real.sqrt (β/l.val))⁻¹) : T₁.t = ε := by
  have v := T₁.tp
  have g : 0 < (l.val:ℝ) := by positivity
  have q : 0 < β := pos_of_mul_pos_left (w.trans_gt g) (sq_nonneg _)
  have d := mul_left_cancel₀ q.ne' ((temperature_sq l q e).trans w.symm)
  nlinarith only [p,v,d]

variable {G₀ : Dens (fine l M)} {E₁ : Branch l M β τ (candidate i t β A G₀)}
    {I₀ : Laws (fine l M)} {F : Dens M} {hs : 0 ≤ heat τ ε}

theorem cut_of_move
    (pre : PrefixBounds s₁ s₂ τ t b c R K δ r D T₀ k n z₀)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i+1 ≤ n)
    (plan : Axial.Schedule (Recorded t c b k book) s₁ s₂ R K t c τ (fun _ => δ) N β₀ k i
      ⟨fine l M,β,C,A,G₀⟩ I₀ J T)
    (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))
    (move₀ : Move s₁ s₂ R K t c ε δ B E₁ W₀)
    (tag : Recorded t c b k book (i+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
      (J.out W₀.cut hs)) :
    ε ≤ δ ∧ LayerCut t c b ε δ (rateOut s₂) r D B E₁ J W₀ hs := by
  have w := recorded_level (last_record plan)
  have a := recorded_level tag
  have link : LinkCosts s₁ s₂ τ t c R K r D (z₀ i) (z₀ (i+1)).grid :=
    pre.spectrum i hi
  rw [← a] at link
  obtain ⟨old,price⟩ := link w.symm move₀
  obtain ⟨q,ker,cv⟩ := pre.kernel
  have par := pre.params i hi
  rw [← a] at par
  obtain ⟨T₁,ready,temp,cut⟩ := par
  have e := equal_heat he sq temp
  have p : 0 ≤ T₀ :=
    (SpatialCost.nonneg _ _).trans ((bal.1 0 (Nat.zero_le _) .empty).1.1 0)
  subst ε δ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pr,core,_⟩ := move₀.data
  refine ⟨T₁.td,⟨_,old⟩,pr,core.germ,smooth_move move₀,move₀.returns,?_,price,?_⟩
  · exact chart_for pre.live pre.strict ker cv pre.same p ready plan bal
      (Nat.le_of_succ_le hi) sq move₀
  · obtain ⟨_,_,u⟩ := tag
    exact fun j => (u j).1

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
