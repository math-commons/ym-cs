import TrialHigh
import OneComponent
import DepthReserve
import TripleLedger
import LocalWindows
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

/-- Data for applying both trial identities to this particular rule.
The three sources, lift and deterministic terms precede the trial input. -/
def TrialData [LinearOrder (Free l M)] (s₁ s₂ : Scale l m₁ H₁) (R K t L₀ T₀ : ℝ) (k : ℤ) (i : LawIndex)
    (B : Branch l M β τ A) (S : YMCS.AnalyticHistory.Map (fine l M) M)
    (T : Parameters) (g : Change l M) :=
  ∃ (G₁ G₂ G₀ : JointSource l M) (V : SeriesMat l M) (L : JointLift l M)
    (H₀ H₂ : YMCS.AnalyticHistory.Family M) (Λ C₁ : ℝ)
    (ready : TwoFields.Coarse.Ready s₂ (C₁+T₀) T),
    0 < t ∧ 0 < τ ∧ 0 < Λ ∧ 2 ≤ l.val ∧ s₂.r = s₁.r ∧ 0 ≤ T₀ ∧
    fixed s₁ (leftLevel k i) (rightLevel k i) R K ≤ C₁ ∧
    TestedRows s₁ B S V t (scaleHigh s₂) (leftLevel k i) R K G₁ L ∧
    TestedRows s₁ B S V t (scaleHigh s₂) (rightLevel k i) R K G₂ L ∧
    TestedRows s₁ B S V t (scaleHigh s₂) 0 R K G₀ L ∧
    LiftGerm B t (scaleHigh s₂) V L ∧
    HessianGerm B t Λ H₀ ∧ Payment B t (leftLevel k i) (rightLevel k i) H₂ ∧
    Eligible s₂.disk.data.pos t L₀ (H₀+H₂) ∧
    g = addIncoming volume (H₀+H₂) (joined G₁ G₂ G₀) L ready

/-- The very same stage, upper action, branch output, rule, and prices.
Index by both levels to avoid casts between equal shapes. -/
inductive TrialStep (s₁ s₂ : Scale l m₁ H₁) (R K t τ L₀ T₀ δ C₂ : ℝ) (k : ℤ) (n : ℕ) :
    {v w : Level} → Sub v w → (LawIndex → Rule v w) → Prop where
  | actual {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)}
      {A : Field (fine l M) → ℝ} {G : Dens (fine l M)} {F : Dens M}
      {S : YMCS.AnalyticHistory.Map (fine l M) M} {g : LawIndex → Change l M}
      [LinearOrder (Free l M)] (B : Branch l M β τ A) (T : Parameters)
      (stage : Inputs.Stage l τ n (fine l M) β C A)
      (ok : Solved τ M (β/l.val) (Schur.step l M τ C) B.output)
      (cut : T.δ = δ) (temperature : T.t = (Real.sqrt (β/l.val))⁻¹)
      (price : TwoFields.Coarse.highPrice l T.u = C₂)
      (data : ∀ i, TrialData s₁ s₂ R K t L₀ T₀ k i B S T (g i)) :
      TrialStep s₁ s₂ R K t τ L₀ T₀ δ C₂ k n
        (v := ⟨fine l M,β,C,A,G⟩) (w := ⟨M,β/l.val,Schur.step l M τ C,B.output,F⟩) S g

def Trace (s₁ s₂ : Scale l m₁ H₁) (R K t τ L₀ T₀ C₂ : ℝ) (k : ℤ)
    (cuts : ℕ → ℝ) (n h : ℕ) {z : ℕ → Level} (u : Ledger z) :=
  (∀ j < n, TrialStep s₁ s₂ R K t τ L₀ T₀ (cuts j) C₂ k j (u.W j) (u.g j)) ∧
  (∀ j < n, ∀ i, Supplies s₂.disk.data.pos (t/2) T₀ L₀ (u.W j) (u.g j i)) ∧
  (∀ j ≤ n, ∀ i, RealStored s₂.disk.data.pos (t/2) (3*T₀/4) (u.rows j i)) ∧
  ∃ (P : ∀ i, Sub (z i) (z (i+1))) (ξ c d : ℝ),
    YMCS.AnalyticHistory.Window s₂.r (cellCost s₂.r l) ξ 0 L₀ T₀ c d h ∧
    (∀ j < n, CloseMaps s₂.disk.data.pos (cellCost s₂.r l) ξ (P j) (u.W j)) ∧
    ∀ i ≤ n, ∀ j, ∀ a : j ≤ i, i-j = h →
      YMCS.AnalyticHistory.Tested s₂.disk.data.pos c d (pieceMap P j i a)

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
