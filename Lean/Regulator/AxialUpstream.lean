import AxialUnweighted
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

variable {J₂ : Laws (z₀ n).grid}
  (plan : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts
    (z₀ 0).grid (z₀ 0).coupling k i v I₁ J₁ T')
  (p₃ : 0 ≤ C₃)
  (a₀ : Admissible p₀ (Forest.Fold.responseCost C₃ r (t/2) μ) H₀ t₃ T₃ B₀)
  (prices : book.Balanced s₂ t L₀ T₀ n) (hc : 0 < c) (cb : c < b)

lemma two_ratios {m z V P Q : ℝ} (u : 0 < m) (s : 0 < z)
    (d : Real.log (m/z) ≤ P) (w : V/m ≤ Real.exp Q) : V/z ≤ Real.exp (P+Q) := by
  rw [Real.exp_add]
  have y := (Real.log_le_iff_le_exp (div_pos u s)).mp d
  calc
    _ = m/z * (V/m) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left w (div_pos u s).le).trans
      (mul_le_mul_of_nonneg_right y (Real.exp_pos _).le)

include plan p₃ a₀ prices hc cb in
theorem preceding_of_price {price : ℕ → ℝ}
    (nz : 0 < ‖(original z₀ k).trace‖)
    (cal : ∀ j ≤ n, Real.log (mass book k j / ‖(original z₀ k).trace‖) ≤ price j) (hi : i ≤ n)
    (h : B₀ ≤ v.coupling) (vol : p₀.v = boxSize v)
    (periods : Periods C₃ r t μ H₀ v.grid)
    (energy : Schedule.every (Energy C₃ r t μ) plan)
    (pos : Schedule.tails p₀.d t₃ T₃ plan) :
    ∀ j < i, ∃ X Y, OnLedger (z₀ j) book k j X Y ∧ Energy C₃ r t μ j (z₀ j) Y ∧
      Y.mass / ‖(original z₀ k).trace‖ ≤
        Real.exp (price j +
          (p₀.K + p₀.L*p₀.v*(z₀ j).coupling)) := by
  have single (i : ℕ) (le : i ≤ n) {v : Level} {I J : Laws v.grid} {T : Profile v.grid}
      (path : Schedule (Recorded t c b k book) s₁ s₂ R K t c τ cuts
        (z₀ 0).grid (z₀ 0).coupling k i v I J T)
      (en : Energy C₃ r t μ i v J) (a : B₀ ≤ v.coupling) (y : p₀.v = boxSize v)
      (width : Periods C₃ r t μ H₀ v.grid)
      (mom : 0 < i → Tilt (original z₀ k) J
        (momentPrice v.grid v.coupling T₃) (energyWeight t₃ v.coupling)) :
      ∃ X Y, OnLedger (z₀ i) book k i X Y ∧ Energy C₃ r t μ i (z₀ i) Y ∧
        Y.mass / ‖(original z₀ k).trace‖ ≤
          Real.exp (price i +
            (p₀.K + p₀.L*p₀.v*(z₀ i).coupling)) := by
    have e := fixes_tag path.run.tested
    subst v
    refine ⟨I,J,⟨path.run.forget.realized.1,read_loss prices le hc.le cb path.run⟩,en,
      two_ratios (mass_pos ..) nz (cal _ le) ?_⟩
    rw [← read_mass prices le hc.le cb path.run]
    exact variation path a₀ width a y en mom
  induction plan with
  | start => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | @next i M β C A G F B I J T E W ε past y z w h₀ m tag ih =>
    change B₀ ≤ β/l.val at h
    have x : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.property
    have j : B₀ ≤ β :=
      (le_mul_of_one_le_right a₀.low.le x).trans
        ((le_div_iff₀ (zero_lt_one.trans_le x)).mp h)
    have v : p₀.v = boxSize (⟨fine l M,β,C,A,G⟩ : Level) := vol.trans (length_step l M β).symm
    have u := periods.finer p₃ l
    have b₁ := Nat.le_of_succ_le hi
    intro r hr
    rcases (Nat.le_of_lt_succ hr).eq_or_lt with e|e
    · subst r
      exact single i b₁ past (past.last energy.1) j v u pos.2.2
    exact ih b₁ j v u energy.1 pos.1 r e

include plan p₃ a₀ prices hc cb in
theorem preceding {D₀ S₀ : ℝ}
    (cal : Return l C₂ C₃ D₀ H₀ T₃ S₀ book k n J₂) (hi : i ≤ n)
    (h : B₀ ≤ v.coupling) (vol : p₀.v = boxSize v)
    (periods : Periods C₃ r t μ H₀ v.grid)
    (energy : Schedule.every (Energy C₃ r t μ) plan)
    (pos : Schedule.tails p₀.d t₃ T₃ plan) :
    ∀ j < i, ∃ X Y, OnLedger (z₀ j) book k j X Y ∧ Energy C₃ r t μ j (z₀ j) Y ∧
      Y.mass / ‖(original z₀ k).trace‖ ≤
        Real.exp (report l C₂ C₃ D₀ H₀ T₃ S₀ z₀ n j +
          (p₀.K + p₀.L*p₀.v*(z₀ j).coupling)) :=
  preceding_of_price plan p₃ a₀ prices hc cb cal.1.1 cal.2 hi h vol periods energy pos

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
