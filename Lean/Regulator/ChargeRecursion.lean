import CenteredCharge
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

variable {z₀ : ℕ → Level} {i : ℕ} {a : ℝ} {book : Ledger z₀}
  {C₂ C₃ : ℝ}

def Stages (z : ℕ → Level) := ∀ i, Rows (z (i+1)).grid

def Refined (book : Ledger z₀) (h : 0 < r) (t b : ℝ) (n : ℕ)
    (H : Stages z₀) :=
  ∀ j < n, Accessible (book.W j) t ∧ LowCost h t (b/(z₀ (j+1)).coupling) (H j) ∧
    delta (book.charge j) = discrepancy (H j) 0 ∧
    ∀ᶠ u in 𝓝 (0 : AngleSlot (z₀ (j+1)).grid → ℝ),
      discrepancy (output (book.g j) (book.rows j)) u = discrepancy (centered (H j)) u

lemma eq_price (p : 0 < v.coupling) (b : ℝ) :
    b * (temperature v)^2 = b / v.coupling := by
  rw [temperature,inv_pow,Real.sq_sqrt p.le,div_eq_mul_inv]

variable (pay : book.Balanced s₂ t L₀ T₀ n) (p : 0 < t)
    (pos : ∀ i ≤ n, 0 < (z₀ i).coupling)
    (small : ∀ i < n, SmallStep s₂.disk.data.pos t T₀
      (C₂*(temperature (z₀ (i+1)))^2) (book.W i) (book.g i))

include pay p pos small in
theorem charges : ∃ H, Refined book s₂.disk.data.pos t C₂ n H := by
  have w (j : ℕ) : ∃ H : Rows (z₀ (j+1)).grid, j < n →
      Accessible (book.W j) t ∧ LowCost s₂.disk.data.pos t (C₂/(z₀ (j+1)).coupling) H ∧
      delta (book.charge j) = discrepancy H 0 ∧
      ∀ᶠ u in 𝓝 (0 : AngleSlot (z₀ (j+1)).grid → ℝ),
        discrepancy (output (book.g j) (book.rows j)) u = discrepancy (centered H) u := by
    by_cases a : j < n
    · obtain ⟨d,r⟩ := small j a
      obtain ⟨H,e,w⟩ := r _ (pay.1 j a.le)
      rw [eq_price (pos _ a)] at e
      exact ⟨H,fun _ => ⟨d,e,separate p d (pay.1 j a.le) (pay.2 j a).2 w⟩⟩
    exact ⟨0,fun k => (a k).elim⟩
  choose H f using w
  exact ⟨H,f⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
