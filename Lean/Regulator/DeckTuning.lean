import DeckSchedule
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


open Smoothing.MatrixData Criterion VacuumDensity Inputs

theorem tuned_pair (input : ThreeDisk l τ L₀) :
    ∃ (s₁ s₂ : Scale l 1 1) (C₁ : ℝ) (A₀ : Frame.Chart) (r : ℝ) (h : 0 < r)
      (D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ : ℝ) (w₀ : ℕ),
      Tuned R D₀ K ρ δ₀ ∧ Gate t ∧ s₂.r = s₁.r ∧
      SelectedThree C₁ s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ L₀ w₀ := by
  obtain ⟨C₁,_,A₀,α,D,J,δ,m,Λ,D₁,E,q,p,g⟩ := input
  obtain ⟨R,D₀,σ,b₀,κ,_,b,_,f⟩ := g α p le_rfl
  obtain ⟨s₁,_,K,H,_,_,z⟩ := f 1 1 zero_lt_one zero_lt_one
  obtain ⟨_,e₀⟩ := z.exists
  obtain ⟨_,_,_,_,_,_,_,first⟩ := e₀ b₀ b le_rfl
  obtain ⟨pr,d,δp⟩ := selected_signs first
  obtain ⟨ρ,e,v,u⟩ := (z.and (tuning_again pr d δp K J σ b₀)).exists
  obtain ⟨_,_,disk,s₂,eq,_,_,sel⟩ := e b₀ b le_rfl
  exact ⟨s₁,s₂,C₁,A₀,α,p,D,K,R,D₀,δ,J,ρ,_,m,Λ,D₁,E,q,H,v,admits_gate disk u,eq,sel⟩

lemma priced_both (gate : Gate t) (h : 0 < r) (hs : c ≤ 1)
    (p : Squares.linkPrice * (t*c) ≤ Forest.Repeated.width)
    (nn : 0 ≤ D) (k : ℤ) (s₂ : Scale l m₁ H₁) :
    ∃ cost μ, FoldBudget l k t c (rateOut s₂) r D cost μ := by
  have m := rate_pos s₂
  refine ⟨max (bill k) (Comparison.multiplicity l * (288+D/2)),
    min decayRate (min r (rateOut s₂/4)),gate,hs,p,m.le,h.le,nn,
    lt_min decayRate_pos (lt_min h (by positivity)),(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),min_le_left _ _,le_max_left _ _,le_max_right _ _⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
