import HistoryMass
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

/-- Retain auxiliary information about the chosen levels through the
reference calibration. It is imposed only on the selected run. -/
def Along (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop) :=
  ∀ (n : ℕ) (M : Shape) (β : ℝ), p.B ≤ β →
    ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
      (z n).grid = M ∧ (z n).coupling = β ∧
      (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
      EnergyRun p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.r p.d τ p.L p.T p.C₂ p.C₃ k
        n z W (fun _ => p.ε) ∧
      Q n z ∧
      HistoryTests p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.d p.ε τ p.L p.T k
        n z p.m p.r₀ p.C p.c₀ p.t₀

def FixedAlong (p : Setup l τ k) (Q : ℕ → (ℕ → Level) → Prop) (M : Shape) :=
  ∃ H D, 0 < H ∧ Forest.Prices p.c₀ D ∧
    ∀ᶠ β : ℝ in atTop, 0 < β ∧
      ∀ n : ℕ, ∃ (z : ℕ → Level) (W : ∀ i, Sub (z i) (z (i+1))),
        (z n).grid = M ∧ (z n).coupling = β ∧
        (∀ i ≤ n, (z i).coupling = β*l.val^(n-i)) ∧
        Q n z ∧ MassAt p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.r p.d τ p.L p.T p.C₂ p.C₃ k
          n z W (fun _ => p.ε) H p.C p.t₀ D

/-- Chapter 5 with only the two positive comparisons left in Chapter 4.
H is independent of the coupling and the length of the history.
It may depend on the fixed terminal torus. -/
theorem RateRange.mass_along {Q : ℕ → (ℕ → Level) → Prop} {γ : ℝ} (hl : 2 ≤ l.val) (ht : 0 < τ) (j₀ : 0 < γ)
    (s : RateRange S₀ m' γ) (g : S₀.m ≤ m'.val)
    (along : Along S₀ Q) :
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    count M ≤ P*(j:ℝ)^3 → FixedAlong S₀ Q M := by
  intro P
  filter_upwards [ready_shape P S₀.C₃ S₀.T S₀.r S₀.t S₀.s₂.disk.data.pos,
    eventually_ge_atTop m'.val] with j u j₁
  intro M wide bound
  have tall : Tall m'.val M := by
    intro i
    have e := wide i
    omega
  have t₀ : Tall S₀.m M := fun i => g.trans (tall i)
  obtain ⟨p,w⟩ := u M wide bound
  obtain ⟨S,cap,_⟩ := make_cap k zero_lt_one wide w
  obtain ⟨H,hh,h₁⟩ := log_prices M k cap
  obtain ⟨K₁,h₂⟩ := bound_energy M (Forest.Fold.responseCost S₀.C₃ S₀.r
    (S₀.t/2) S₀.s₂.r) (1/8)
  obtain ⟨d₁,_,room,bill⟩ := cap_constants (H+1) K₁
  obtain ⟨D,pr⟩ := Forest.prices S₀.low
  obtain ⟨F,o⟩ := eventually_atTop.1 (s.2 _ (Forest.count_pos M))
  have a : 0 < Forest.rejectionRate l γ := by unfold Forest.rejectionRate; positivity
  have b : 0 ≤ Forest.slope S₀.C 0 D := by
    have _ := pr.price
    have _ := S₀.cost
    unfold Forest.slope
    positivity
  have x := tune_cap M hl a S₀.power b (Forest.Fold.price_nn S₀.p₃ S₀.r
    (S₀.t/2) S₀.s₂.disk.data.pos) (cost_pos l S₀.p₂ S₀.p₃).le
    (by norm_num : (0:ℝ) ≤ 1/8) room bill
  refine ⟨H+1,D,by positivity,pr,?_⟩
  filter_upwards [x,last_eventually M k S₀.C D d₁ S₀.power cap.low,
    eventually_ge_atTop F,eventually_ge_atTop S₀.B] with β h last z₁ f
  obtain ⟨p₀,pay,stop⟩ := h
  refine ⟨pay.admissible.low,fun n => ?_⟩
  obtain ⟨z,W,hz,B,levels,run,qz,tests⟩ := along n M β f
  have core := core_at S₀.p₃ hl S₀.room (S₀.ad.trans S₀.hd).le S₀.ad
    cap p pay stop h₁ h₂ hz B run
  refine ⟨z,W,hz,B,levels,qz,remove_tests ?_ (by rwa [hz]) tests⟩
  refine forward_core hl ht S₀.small.le S₀.power pr o ?_ ?_ ?_ ?_ core
  · rwa [B]
  · rwa [hz]
  · change Forest.count (z n).grid / (z n).coupling^3 ≤ Forest.count M
    rw [hz,B]
    exact div_le_self (Forest.count_pos M).le (one_le_pow₀ last.1)
  · rwa [hz,B]

theorem RateRange.mass {γ : ℝ} (hl : 2 ≤ l.val) (ht : 0 < τ) (j₀ : 0 < γ)
    (s : RateRange S₀ m' γ) (g : S₀.m ≤ m'.val) :
    ∀ P : ℝ, ∀ᶠ j : ℕ in atTop, ∀ M : Shape, roomier M j →
    count M ≤ P*(j:ℝ)^3 → FixedMass S₀ M := by
  have z : Along S₀ (fun _ _ => True) := by
    intro n M β b
    obtain ⟨z,W,h,e,q,p,r⟩ := S₀.run n M β b
    exact ⟨z,W,h,e,q,p,trivial,r⟩
  intro P
  filter_upwards [s.mass_along hl ht j₀ g z P] with j e M w u
  obtain ⟨H,D,h,r,k⟩ := e M w u
  refine ⟨H,D,h,r,?_⟩
  filter_upwards [k] with β t
  refine ⟨t.1,fun n => ?_⟩
  obtain ⟨z,W,b,v,f,_,x⟩ := t.2 n
  exact ⟨z,W,b,v,f,x⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
