import ChargeRecursion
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

lemma choose_domain {W : YMCS.AnalyticHistory.Map M N}
    (D : Domain M) (access : Accessible W t) {H : Rows N}
    (low : LowCost h t b H) :
    ∃ E, Tracks D E (t/2) W ∧
      ∀ i, Prepared h (t/2) E b (centered H i) := by
  obtain ⟨T,m⟩ := access D
  have g (i) := (centered_ok low i).2
  choose V y using g
  let E : Domain N := ⟨_,inter_mem T.near (inter_mem (V .signed).near
    (inter_mem (V .empty).near (V .paired).near))⟩
  have w (i) : E.carrier ⊆ (V i).carrier := by
    intro U a
    cases i
    · exact a.2.1
    · exact a.2.2.1
    · exact a.2.2.2
  have inc : E.carrier ⊆ T.carrier := fun _ x => x.1
  refine ⟨E,fun u v r => m u v (related_widen _ inc r),?_⟩
  exact fun i => ⟨(centered_ok low i).1,fun u v r => y i u v (related_widen _ (w i) r)⟩

variable {H' : Stages z₀} (data₁ : Refined book h t C₂ n H')

include data₁ in
theorem comparison_domains :
    ∃ D : ∀ i, Domain (z₀ i).grid, ∀ i < n,
      Tracks (D i) (D (i+1)) (t/2) (book.W i) ∧
      ∀ j, Prepared h (t/2) (D (i+1)) (C₂/(z₀ (i+1)).coupling) (centered (H' i) j) := by
  have u (i : ℕ) (D : Domain (z₀ i).grid) : ∃ E, i < n →
      Tracks D E (t/2) (book.W i) ∧
      ∀ j, Prepared h (t/2) E (C₂/(z₀ (i+1)).coupling) (centered (H' i) j) := by
    by_cases hi : i < n
    · obtain ⟨E,v⟩ := choose_domain D (data₁ i hi).1 (data₁ i hi).2.1
      exact ⟨E,fun _ => v⟩
    exact ⟨⟨_,Filter.univ_mem⟩,fun r => (hi r).elim⟩
  choose E w using u
  let D := Nat.rec (motive := fun i => Domain (z₀ i).grid) ⟨_,Filter.univ_mem⟩ E
  exact ⟨D,fun i hi => w _ (D i) hi⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
