import ActualContrast
import TripleIteration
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
variable {z₀ : ℕ → Level} {i : ℕ} {a : ℝ} {x₀ : Rows M} {book : Ledger z₀}

variable {J₀ : Laws (z₀ i).grid}
  (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
  (exp : Expanded t a d k i (z₀ i) (book.rows i) (book.scalar i) J₀)
  (ad : a < d) (good : J₀.good)

include prices hi exp ad good in
theorem loss_formula (u : AngleSlot (z₀ i).grid → ℝ) (hu : ‖u‖ ≤ a) :
    J₀.loss (expPoint t u) =
      book.offset i + discrepancy (book.rows i) u := by
  have hf : 0 < ∏ j ∈ range i, book.f j :=
    prod_pos fun _ hj => (prices.2 _ ((mem_range.mp hj).trans_le hi)).1
  exact cancel_logs _ k good hf _ _ _ (fun j => (exp j).1.2 _ (hu.trans_lt ad))
    (fun j => (exp j).2.2 u hu)

include prices hi exp ad good in
theorem identity_loss (ha : 0 ≤ a) :
    J₀.loss 1 = book.offset i := by
  have m := loss_formula prices hi exp ad good 0 (by simpa using ha)
  rw [exp_zero,zero_discrepancy (fun j => (prices.1 i hi j).1.2.1),add_zero] at m
  exact m

include prices hi exp ad good in
theorem centered_loss (ha : 0 ≤ a) (u : AngleSlot (z₀ i).grid → ℝ) (hu : ‖u‖ ≤ a) :
    J₀.loss (expPoint t u) - J₀.loss 1 =
      discrepancy (book.rows i) u := by
  rw [loss_formula prices hi exp ad good _ hu,identity_loss prices hi exp ad good ha,
    add_sub_cancel_left]

include prices hi in
lemma Ledger.nonpositive (ha : 0 < a) (ad : a < d)
    (run : PhysicalAt s₁ s₂ R K t a d q τ cuts k i book) :
    (∑ j ∈ range i, delta (book.charge j)) ≤ 0 := by
  obtain ⟨I,J,T,_,_,g,_,_,_,e⟩ := run
  have h : J.a 1 ≠ 0 := by
    rw [← exp_zero (M := (z₀ i).grid) t]
    exact (e .signed).1.2 _ (by simpa using ha.trans ad)
  rw [← book.offset_eq,← identity_loss prices hi e ad g ha.le]
  exact Laws.sign g (Laws.alive g h)

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
