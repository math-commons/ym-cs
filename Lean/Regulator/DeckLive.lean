import DeckCriterion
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


variable {η γ cost : ℝ}

lemma small_entry (w : FoldBudget l k t c η γ D cost μ)
    (q : ‖u‖ ≤ c) : Forest.Repeated.Close Forest.Repeated.width (expPoint t u) := by
  have a : ‖angleInput t u‖ ≤ t*c := by
    have p := w.gate.pos
    rw [angleInput,atField,norm_smul,Real.norm_of_nonneg p.le]
    refine mul_le_mul_of_nonneg_left ?_ p.le
    refine le_trans ?_ ((w.gate.inside (q.trans w.small)).trans q)
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_
    exact norm_le_pi_norm (enter t u) (i,j)
  rw [← w.gate.reads (unit_box (q.trans w.small))]
  exact fun i => (Squares.radius a i).trans w.bare

theorem CutPath.positive (w : FoldBudget l k t c η γ D cost μ) (cb : c < b)
    {F : Field M → ℝ} {X : Laws M}
    (s : CutPath l τ t c b δ η γ D k n β F X) (j : Bool)
    (g : Frames M) (u : AngleSlot M → ℝ) (q : ‖u‖ ≤ c) :
    0 < weightOf j X (rotate g (expPoint t u)) := by
  suffices nz : component X (lawOf j) (expPoint t u) ≠ 0 by
    have h := (positive_regular s.laws.1 j).inv g (expPoint t u)
    rw [← h,positive_component] at nz
    refine lt_of_le_of_ne (positive_nn s.laws.2 j _) ?_
    intro e
    exact nz (Complex.ofReal_eq_zero.mpr e.symm)
  rw [positive_component]
  refine Complex.ofReal_ne_zero.mpr ?_
  cases s with
  | start M β =>
    cases j
    · exact (Real.exp_pos _).ne'
    change Torus.paired β k (expPoint t u) ≠ 0
    rw [Torus.paired,Forest.WilsonBall.det_norm]
    exact mul_ne_zero (Real.exp_pos _).ne'
      (pow_ne_zero _ (pow_ne_zero _ (norm_ne_zero_iff.mpr (nonsingular (small_entry w q)))))
  | next B E W prev he rad step hs d =>
    have e := (d.live (lawOf j)).2 u (q.trans_lt cb)
    rw [positive_component] at e
    exact fun x => e (Complex.ofReal_eq_zero.mpr x)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
