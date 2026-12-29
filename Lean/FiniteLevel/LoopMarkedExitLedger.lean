import LoopMarkedExitCash
/-!
# Positive tests and energy control give all first-rejection prices on one history
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Door
open YMCS.Torus.Vacuum Slice Slice.Continuation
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

open Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

open Combined.Axial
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


variable {J₂ : Laws (z₀ n).grid}
  (path : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts
    (z₀ 0).grid (z₀ 0).coupling k i v I₁ J₁ T')
  (p₃ : 0 ≤ C₃)
  (a₀ : Admissible p₀ (Forest.Fold.responseCost C₃ r (t/2) μ) H₀ t₃ T₃ B₀)
  (prices : book.Balanced s₂ t L₀ T₀ n) (hc : 0 < c) (cb : c < b)
  {limit₀ q₀ : ℝ} {price : ℕ → ℝ}
  (nz : 0 < ‖(original z₀ k).trace‖)
  (cal : ∀ j ≤ n, Real.log (Combined.Axial.mass book k j / ‖(original z₀ k).trace‖) ≤ price j)
  (fee : ∀ j < n, price j + p₀.cap (z₀ j).coupling ≤ limit₀ - q₀*(z₀ j).coupling)

def AllFailures (C₀ q₀ : ℝ) :
    ∀ {i v I₁ J₁ T'}, Schedule test s₁ s₂ R K t c τ cuts N β₀ k i v I₁ J₁ T' → Prop
  | _,_,_,_,_,.start .. => True
  | _,_,_,_,_,.next (n := i) (β := β) (J := J) (W₀ := W) past _ _ _ h _ _ =>
    AllFailures C₀ q₀ past ∧
      Slot.PairSum.unsigned ((restrictTo W t c).cut.fail h) (Slot.PairSum.clip t c i J.a) ≤
        C₀ * Real.exp (-(q₀*β))

include path p₃ a₀ prices hc cb nz cal fee in
theorem failure_bound (hi : i ≤ n)
    (h : B₀ ≤ v.coupling) (vol : p₀.v = boxSize v)
    (periods : Periods C₃ r t μ H₀ v.grid)
    (energy : Schedule.every (Energy C₃ r t μ) path)
    (pos : ClippedTails p₀.d t₃ T₃ path) :
    AllFailures (Real.exp limit₀ * ‖(original z₀ k).trace‖) q₀ path := by
  induction path with
  | start => exact trivial
  | @next i M β C A G F B I J T E W ε past y z w h₀ m tag ih =>
    change B₀ ≤ β/l.val at h
    have x : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.property
    have j : B₀ ≤ β :=
      (le_mul_of_one_le_right a₀.low.le x).trans
        ((le_div_iff₀ (zero_lt_one.trans_le x)).mp h)
    have v : p₀.v = boxSize (⟨fine l M,β,C,A,G⟩ : Level) := vol.trans (length_step l M β).symm
    have u := periods.finer p₃ l
    obtain ⟨f⟩ := positives past a₀ u j (counts (a₀.low.trans_le j) v)
      (past.last energy.1) pos.2
    exact ⟨ih (Nat.le_of_succ_le hi) j v u energy.1 pos.1,
      cash past prices hc cb nz cal fee hi (a₀.low.trans_le j) _ f⟩

#print axioms AllFailures
#print axioms failure_bound

end
end YMCS.Torus.WilsonLoop.Marked.Ball.Door

