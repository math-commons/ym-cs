import AxialTerms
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

open Forest (ph ph_mul ph_positive norm_ph ph_log ph_exp align aligned direction Sector)
open scoped ComplexOrder
variable {S₀ γ : ℝ}

variable {D₄ d₃ A₃ d₄ : ℝ}

structure Tunable (p : Comparison.Budget) (l : ℕ+) (M : Shape)
    (D₃ D₄ H₀ t₃ T₃ d₃ B : ℝ) : Prop where
  size : 1 ≤ B
  admissible : Admissible p D₃ H₀ t₃ T₃ B
  large : p.large B
  growth : 1+p.a ≤ l.val
  fee : p.C = D₄
  volume : p.v = Forest.count M / B^3
  constant : p.K = fixedPart D₃ H₀ t₃
  slope : p.L = gradient D₃ t₃ T₃
  residual : p.R = 0
  rare : p.d = d₃
  decay : p.η = d₃/4

theorem tune_stop (M : Shape) (hl : 2 ≤ l.val) (d : 0 < d₃)
    (s : 0 < t₃) (q : 0 ≤ T₃) (u : 0 ≤ D₃) (x : 0 ≤ D₄) (h : 0 ≤ H₀) :
    ∀ᶠ B in atTop, ∃ p, Tunable p l M D₃ D₄ H₀ t₃ T₃ d₃ B := by
  have y : (2:ℝ) ≤ l.val := by exact_mod_cast hl
  filter_upwards [room_at_top l M d s D₃ D₄ (gradient D₃ t₃ T₃)] with B f
  obtain ⟨b,g,m,e⟩ := f
  have z := zero_lt_one.trans_le b
  let p : Comparison.Budget :=
    ⟨l.val-1,Forest.count M/B^3,D₄,0,gradient D₃ t₃ T₃,fixedPart D₃ H₀ t₃,d₃,d₃/4,
      by linarith only [y],x,le_rfl,by unfold gradient; positivity,
      div_nonneg (Forest.count_pos M).le (pow_nonneg z.le _),d.le,by positivity,e⟩
  have v : 0 ≤ fixedPart D₃ H₀ t₃ := by unfold fixedPart; positivity
  exact ⟨p,b,⟨z,s,u,h,m,le_rfl,div_le_self v b⟩,⟨z,g⟩,
    by change 1 + ((l.val:ℝ)-1) ≤ _; linarith only,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

lemma Tunable.nonneg (w : Tunable p₀ l M D₃ D₄ H₀ t₃ T₃ d₃ B₀)
    (q : 0 ≤ T₃) (s : 0 < S₀) : 0 ≤ sizeCost M D₃ H₀ t₃ T₃ S₀ := by
  rw [sizeCost,← w.constant,← w.slope]
  have k := w.admissible.constant
  have g := w.admissible.energy
  have y := w.admissible.residual
  have b₁ := p₀.tilt
  have := Forest.count_pos M
  positivity

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
