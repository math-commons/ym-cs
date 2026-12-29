import ForwardCore
import CapIteration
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

/-- The bounded samples can use a different terminal shape from
the desired reference. The common rate and beta threshold precede
the number of integrations. -/
def FacesIteration (l : ℕ+) (τ : ℝ) (k : ℤ) :=
  ∃ (s₁ s₂ : Scale l 1 1) (R K t a b c r d ε L T C₂ C₃ : ℝ),
    0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 < t ∧ a < d ∧ d < 1 ∧
    Reserve t a b c r s₂ ε ∧
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, Forest.Fold.roomier M j →
    Forest.count M ≤ P*(j:ℝ)^3 →
    ∃ H : ℝ, 0 < H ∧
    ∀ (m : ℕ) (r₀ ρ₀ C₀ c₀ t₀ V A : ℝ),
    Forest.Tall m M → 0 < r₀ → 0 < ρ₀ → 0 ≤ C₀ → 0 < c₀ → 0 < t₀ → 1 ≤ V →
    (∀ᶠ B : ℝ in atTop, ∀ n, Forest.TwoSamples l τ r₀ ρ₀ k m n B C₀ c₀ t₀ V A) →
    ∃ D, Forest.Prices c₀ D ∧
    ∀ᶠ β : ℝ in atTop, 0 < β ∧ (Real.sqrt β)⁻¹ ≤ ε ∧
    ∀ n : ℕ, ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      ∀ δ, (Real.sqrt β)⁻¹ ≤ δ → δ ≤ ε →
      FacesAt s₁ s₂ R K t a b c r d τ L T C₂ C₃ k n z W (fun _ => δ)
        H r₀ ρ₀ C₀ c₀ t₀ D

theorem forward_iteration (hl : 32 ≤ l.val) (ht : 0 < τ)
    (h : CapIteration l τ k) : FacesIteration l τ k := by
  obtain ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,h₂,h₃,u,v,w,slack,all⟩ := h
  refine ⟨s₁,s₂,R,K,t,a,b,c,r,d,ε,L,T,C₂,C₃,h₂,h₃,u,v,w,slack,fun P => ?_⟩
  filter_upwards [all P] with j ready
  intro M width limit
  obtain ⟨S,H,d₁,sp,hp,_,caps⟩ := ready M width limit
  refine ⟨H,hp,?_⟩
  intro m r₀ ρ₀ C₀ c₀ t₀ V A tall hr hρ hC hc ht₀ hv pair
  obtain ⟨D,p⟩ := Forest.prices hc
  let γ := min (t₀*r₀) (ρ₀/(2*τ)) / 32
  have j₀ : 0 < γ := by unfold γ; positivity
  have n₀ : 32*γ = min (t₀*r₀) (ρ₀/(2*τ)) := by unfold γ; ring
  have y := Forest.uniform_return hl hr.le p ht₀.le hC ht hv j₀
    (n₀.trans_le (min_le_left _ _)) (n₀.trans_le (min_le_right _ _))
    (Forest.count_pos M) pair
  obtain ⟨F,o⟩ := eventually_atTop.1 y
  have l₀ : 0 < Forest.rejectionRate l γ := by unfold Forest.rejectionRate; positivity
  have s₀ : 0 ≤ Forest.slope C₀ 0 D := by
    have _ := p.price
    unfold Forest.slope
    positivity
  refine ⟨D,p,?_⟩
  filter_upwards [caps _ _ _ l₀ ht₀ s₀,last_eventually M k C₀ D d₁ ht₀ sp,
    eventually_ge_atTop F] with β active last z₁
  refine ⟨active.1,active.2.1,fun n => ?_⟩
  obtain ⟨z,W,g,B,levels,_,const,_⟩ := active.2.2 n
  refine ⟨z,W,g,B,levels,fun δ e f => ?_⟩
  refine forward_core (by omega) ht hr.le ht₀ p o ?_ ?_ ?_ ?_ (const δ e f)
  · rwa [B]
  · rwa [g]
  · change Forest.count (z n).grid / (z n).coupling^3 ≤ Forest.count M
    rw [g,B]
    exact div_le_self (Forest.count_pos M).le (one_le_pow₀ last.1)
  · rwa [g,B]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
