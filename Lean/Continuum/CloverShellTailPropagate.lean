import CloverShellTailSchedule
/-! Sum all admissible choices simultaneously through the actual recurrence. -/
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

variable (seq : ∀ i < n, RowStep l (z₀ i) (z₀ (i+1)))
  (sharp : Sharp l book C₂ C₃ n)
variable {bgt : Comparison.Budget}
variable (prices : book.Balanced s₂ t L₀ T₀ n) (ha : 0 < a) (ad : a < d)
  (plan : Schedule (Recorded t a d k book) s₁ s₂ R K t a τ cuts
    (z₀ 0).grid (z₀ 0).coupling k i v I₁ J₁ T')
  (fit : Fits bgt l C₂ C₃ z₀ n)

open YMCS.Marked.Shell.MarkFlow (Flexible)
variable {p₀ : Setup l τ k}
include prices seq sharp ha ad plan fit

theorem propagate_flexible (hi : i ≤ n) (h : Schedule.flex bgt plan)
    (enter : Schedule.admits p₀.r₀ p₀.r₀ plan) (ht : 0 < τ) (hl : 4 ≤ l.val)
    (gap : bgt.η = bgt.d/4) :
    Comparison.Grid bgt (original z₀ k) I₁ J₁ v.coupling ∧
    Flexible p₀ bgt i v.coupling (original z₀ k) I₁ J₁ := by
  induction plan with
  | start v _ _ tag =>
    have e := fixes_tag tag
    subst v
    have v := Comparison.Grid.start (z₀ 0).grid (z₀ 0).coupling k (Fits.large seq fit hi)
    refine ⟨v,_,.bare _ _,?_⟩
    intro x h
    rw [show x = 0 from h]
    exact (mul_pos (Laws.scale_pos v.positive _) (Real.exp_pos _)).le
  | @next i M β C A G F B I J T E W ε past e z w h₀ c tag ih =>
    obtain ⟨r,⟨c₀⟩,all⟩ := h
    have f := congrArg Level.coupling (fixes_tag past.run.tested)
    change β = (z₀ i).coupling at f
    have b := congrArg Level.coupling (fixes_tag tag)
    change β/l.val = (z₀ (i+1)).coupling at b
    have lo : i < n := hi
    have moved := RecordedRun.next past.run e z w h₀ c tag
    have u := live moved ha ad
    have high := Fits.large seq fit hi
    have g := Fits.grows seq fit lo
    have m := Fits.charge seq sharp fit k lo
    rw [← read_mass prices lo.le ha.le ad past.run,
      ← read_mass prices hi ha.le ad moved,← b] at m
    rw [← b,← f] at g
    rw [← b] at high
    obtain ⟨old,t⟩ := ih lo.le r enter.1
    refine ⟨(Comparison.Grid.carry old h₀ high g u m c₀).1,?_⟩
    have pl : (0:ℝ) < l.val := by positivity
    apply Flexible.carry _ _ W.cut h₀ (heat_step e ht w) enter.2 high _ hl gap m
    all_goals simp only [mul_div_cancel₀ _ pl.ne']
    all_goals first | exact t | exact old | exact g | exact all

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation


