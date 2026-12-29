import DeckMatch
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
variable {η γ : ℝ}

def Prices (E : Branch l M β τ P) (t c γ K : ℝ) :=
  ∀ u : AngleSlot M → ℝ, ‖u‖ ≤ c → ∀ W : CoreForm E t u, ∀ i j,
    Real.exp (γ*dist (anchor l M i) (anchor l M j)) *
      ∑ a : Axis, |applyReal W.symm Real.log (pulse j a) i a| ≤ K

lemma prices_at (gate : Gate t) (cover : Covers t q d) (margin : c < d)
    (core : AtCore B P Q E q m H r D) (pr : P =ᶠ[𝓝 1] A)
    (spec : Spectral B t μ Λ ν θ hr Z) (pos : PositiveChart Λ θ Z V)
    (pp : 0 < Λ) (nn : 0 ≤ ν) (qq : 0 ≤ θ)
    (budget : logBudget Λ ν θ ≤ K) :
    Prices E t c a₁ K :=
  fun _ hu W i j => (physical_log_rows gate cover core pr spec pos pp nn qq
    (hu.trans_lt margin) W i j).trans budget

def AtPoint (W : Comparison.Window l M) (F : Field (fine l M) → ℝ)
    (τ t c ε δ γ K η : ℝ) (A : Field (fine l M) → ℝ)
    (V₁ : Field M) (U₁ : Field (fine l M)) (O : Op l M)
    {L : Type} {n : ℝ} (geo : Conditioning.Cover (Free l M) L n) :=
  ∃ P : Form (Slice.bare l M τ A V₁ U₁), P.op = O ∧
    Comparison.Identifies W P ε (δ/ε) ∧
    (∀ X ∈ Gibbs.box (Free l M) (δ/ε), Reenters t c (Comparison.displaced P ε X)) ∧
    Gibbs.Density geo η (δ/ε) (physicalPacket P F ε (δ/ε)) ∧
    ∀ i j, Real.exp (γ*dist (anchor l M i) (anchor l M j)) *
      ∑ a : Axis, |applyReal P.symm Real.log (pulse j a) i a| ≤ K

theorem at_point (sm : SmoothBranch E t c)
    (z₁ : ChartFor τ t c ε δ η (normalizedAction β P) E.center J W₀)
    (r₀ : Prices E t c γ K) (j : Bool) (hu : ‖u‖ ≤ c)
    {L' : Type} {n' : ℝ} (geo : Conditioning.Cover (Free l M) L' n')
    (dst : ∀ i j, geo.d i j = dist (anchor l M i) (anchor l M j)) :
    AtPoint W₀ (weightOf j J) τ t c ε δ γ K η (normalizedAction β P)
      (expPoint t u) (E.center (expPoint t u)) (localOp E t u) geo := by
  obtain ⟨_,_,e,h⟩ := sm
  obtain ⟨F,a,b,f⟩ := z₁.reads _ hu
  exact ⟨F,(h _ (hu.trans_lt e)).2.2 F,a,b,f j geo dst,r₀ _ hu F⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
