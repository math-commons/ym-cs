import ActualPaid

/-!
# The signed interaction is available along every recorded step
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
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

variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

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


variable {I₀ : Laws (fine l M)} {F : Dens M} {hs : 0 ≤ heat τ ε}

theorem source_of_move
    (pre : PrefixBounds s₁ s₂ τ t b c R K δ r D T₀ k n z₀)
    (bal : book.Balanced s₂ t L₀ T₀ n) (hi : i+1 ≤ n)
    (plan : Axial.Schedule (Recorded t c b k book) s₁ s₂ R K t c τ (fun _ => δ) N β₀ k i
      ⟨fine l M,β,C,A,G₀⟩ I₀ J T)
    (he : 0 < ε) (sq : β*ε^2 = (l.val:ℝ))
    (move₀ : Move s₁ s₂ R K t c ε δ B E₁ W₀)
    (tag : Recorded t c b k book (i+1) ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩
      (J.out W₀.cut hs)) :
    ExactSource s₂ E₁ t c ε δ J.a := by
  have a := recorded_level tag
  obtain ⟨q,ker,cv⟩ := pre.kernel
  have par := pre.params i hi
  rw [← a] at par
  obtain ⟨T₁,ready,temp,cut⟩ := par
  have e := equal_heat he sq temp
  have p : 0 ≤ T₀ :=
    (SpatialCost.nonneg _ _).trans ((bal.1 0 (Nat.zero_le _) .empty).1.1 0)
  subst ε δ
  exact paid_source pre.live pre.strict ker cv pre.same p ready sq
    plan.run.forget.identifies.2.1 (last_record plan) bal (Nat.le_of_succ_le hi) move₀ .signed

#print axioms source_of_move

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
