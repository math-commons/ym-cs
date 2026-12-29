import PricedContrast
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
variable (geo : Geometry s₁ s₂ τ h D K R D₀ δ₀ J₀ ρ t b d₀ y k)
    (ht : 0 < τ) (hl : 2 ≤ l.val) (upper : 0 < Λ)
    (ds : Conversion.Disk t J₀) (ang : J₀*t ≤ 1) (lo : 0 ≤ θ)
    (eq : s₂.r = s₁.r) (rate : s₂.r ≤ r)
    (dr : s₁.r ≤ r*(1/l.val)) (budget : BudgetAt s₁ r D R D₂ t)
    (grid : ∀ k : ℤ, Grid l s₁.disk.data.pos t k (k.natAbs*C₁)) (p : 0 ≤ T₀)

variable {z₀ : ℕ → Level} {S₀ W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {params : ℕ → Parameters} {c₁ d₁ d₂ : ℝ} {w₀ : ℕ}
  (past : Prefix l τ h s₁.disk.data.pos D K R D₀ δ₀ J₀ ρ t n z₀)
  (links : ∀ i < n, Coupled s₁ s₂ A₀ τ h D K R D₀ δ₀ J₀ ρ t μ Λ D₁ D₂ θ
    (z₀ i) (z₀ (i+1)) (S₀ i) (W i))
  (cut : ∀ i < n, cuts i ≤ y)
  (sched : Propagation.Assembly.Moving.Sequence.Schedule s₂ (fixedAll s₁ k R K + T₀)
    d₁ n z₀ cuts params)

variable (all : EveryWindow l s₁.r R J₀ δ₀ ρ c₁ d₂ w₀)
    (linear : ∀ i ≤ n, ∀ j, ∀ a : j ≤ i, i-j = w₀ →
      YMCS.AnalyticHistory.Tested s₂.disk.data.pos c₁ d₂ (pieceMap S₀ j i a))
    (hi : θ < 1)
    (kn : T₀ = Propagation.Assembly.Moving.Sequence.target l s₂.r w₀ 0
      (addAll s₁ r θ C₁ k))

variable {book : Ledger z₀}

def controlled (s : Scale l m H) (w : ℕ) (u : ℝ) :=
  Propagation.Assembly.Moving.Sequence.target l s.r w 0
    (2*TwoFields.Coarse.highPrice l u)

include past in
lemma ordered_couplings :
    (∀ i ≤ n, 0 < (z₀ i).coupling) ∧
    ∀ i j, i ≤ j → j ≤ n → (z₀ j).coupling ≤ (z₀ i).coupling := by
  have pos (i : ℕ) (hi : i ≤ n) : 0 < (z₀ i).coupling :=
    (Schur.history (tower_properties (Slice.data (Route.ends _ _ (past.2.1 i hi)).1).2.1).1).1
  refine ⟨pos,?_⟩
  intro i j u v
  rw [past_coupling h past _ v,past_coupling h past _ (u.trans v)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by exact_mod_cast l.property) (Nat.sub_le_sub_left u n))
    (pos n le_rfl).le

include eq past links linear all in
theorem priced_schedule (p : 0 < t) (pay : book.Balanced s₂ t L₀ T₀ n)
    (e : book.W = W)
    (small : ∀ i < n, SmallStep s₂.disk.data.pos t T₀
      (TwoFields.Coarse.highPrice l d₁ * (temperature (z₀ (i+1)))^2) (book.W i) (book.g i)) :
    Priced book s₂.disk.data.pos t (TwoFields.Coarse.highPrice l d₁) (controlled s₂ w₀ d₁) n := by
  obtain ⟨pos,mono⟩ := ordered_couplings past
  obtain ⟨H,w⟩ := charges pay p pos small
  rw [← eq] at all
  have low : 0 ≤ 2*TwoFields.Coarse.highPrice l d₁ := by
    unfold TwoFields.Coarse.highPrice
    positivity
  exact priced w pay p pos mono S₀ (by rw [e]; exact fixed_rate h eq links)
    (all _ _ (le_refl 0) low) linear

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
