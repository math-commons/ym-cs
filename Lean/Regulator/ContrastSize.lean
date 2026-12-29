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

open TwoFields.Coarse (rawHigh highPrice trimRows)

lemma price_real {F : YMCS.AnalyticHistory.Family M} (f : YMCS.AnalyticHistory.fits h F b)
    (hu : Propagation.Box u) :
    |(sumAt F u).re| ≤ Fintype.card (Site M)*b := by
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold sumAt
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _y : Site M, b := by
      apply sum_le_sum
      intro i _
      rw [← Scalar.read _ _ hu]
      exact (contract _ _).trans ((boundNorm _ _).trans (f i))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]

lemma low_at_zero {Y : Rows M} (f : LowCost h t b Y) :
    |discrepancy Y 0| ≤ 2 * Fintype.card (Site M) * b := by
  have z : Propagation.Box (0 : AngleSlot M → ℝ) := fun _ => by simp
  have g (i) := abs_le.mp (price_real (f i).1 z)
  unfold discrepancy delta
  exact abs_le.mpr ⟨by linarith only [g .signed,g .empty,g .paired],
    by linarith only [g .signed,g .empty,g .paired]⟩

variable {z₀ : ℕ → Level} {i : ℕ} {a : ℝ} {book : Ledger z₀}
  {C₂ C₃ : ℝ}

lemma Ledger.increment_bound (f : Priced book h t C₂ C₃ n) (a : i < n) :
    |book.offset (i+1) - book.offset i| ≤
      2 * Fintype.card (Site (z₀ (i+1)).grid) * C₂ / (z₀ (i+1)).coupling := by
  obtain ⟨_,_,q,_⟩ := f
  rw [book.offset_next,(q i a).2.2.1,mul_div_assoc]
  exact low_at_zero (q i a).2.1

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
