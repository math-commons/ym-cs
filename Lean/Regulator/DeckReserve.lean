import DeckTuning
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


open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}
  {m₂ : ℕ} {r₀ c₀ t₀ η ρ₁ y₁ B₀ C₀ R₀ L₁ r₁ : ℝ}

theorem reserve_pair (s₂ : Scale l m₁ H₁) (g : Gate t) (ha : 0 < a) (e : 0 < ε)
    (j : 0 < η) (v : 0 < r₀) (L : ℝ) :
    ∃ b c r ε', ε' ≤ ε ∧ Reserve t a b c r s₂ ε' ∧ Inside t b η ∧ Inside t b r₀ ∧
      (∃ q, GoodKernel l q ∧ Covers t q b) ∧ Squares.linkPrice * (t*c) ≤ Forest.Repeated.width ∧
      ∀ u, 0 < u → u ≤ ε' →
        ∃ T, TwoFields.Coarse.Ready s₂ L T ∧ T.t = u ∧ T.δ = ε' := by
  obtain ⟨q,p,ker⟩ := kernel_patch l
  obtain ⟨s,cov⟩ := covers p g
  obtain ⟨z,d',zp,dp,ready⟩ := TwoFields.Coarse.prepare s₂ L
  obtain ⟨r,h⟩ := Forest.Fold.rooms (half_pos g.pos) ha
  obtain ⟨b₀,k,u,w⟩ := inside g.pos (lt_min h.width (lt_min j v)) ha
  have f := mul_pos Squares.linkPrice_pos g.pos
  let b := min b₀ (min s (Forest.Repeated.width/(Squares.linkPrice*t)))
  have hb : 0 < b := lt_min k (lt_min cov.1 (div_pos Forest.Repeated.width_pos f))
  have y : b ≤ b₀ := min_le_left _ _
  have cs : b ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have l₀ : Squares.linkPrice * (t*(b/2)) ≤ Forest.Repeated.width := by
    rw [← mul_assoc,mul_comm]
    exact (le_div_iff₀ f).mp ((half_lt_self hb).le.trans
      ((min_le_right _ _).trans (min_le_right _ _)))
  have m : Inside t b (min r (min η r₀)) := by
    rintro M V ⟨u,z,rfl⟩
    exact w ⟨u,Metric.closedBall_subset_closedBall y z,rfl⟩
  let δ := min (min ε (b/2*scaleHigh s₂)) (min z d')
  have pp : 0 < δ := lt_min (lt_min e (mul_pos (half_pos hb) (positive_high s₂))) (lt_min zp dp)
  refine ⟨b,b/2,r,δ,(min_le_left _ _).trans (min_le_left _ _),
    ⟨h,?_,y.trans u,half_pos hb,half_lt_self hb,pp,(min_le_left _ _).trans (min_le_right _ _)⟩,
    ?_,?_,⟨q,ker,hb,cs.trans_lt cov.2.1,fun h => cov.2.2 (h.trans_le cs)⟩,l₀,?_⟩
  · exact fun p i => (m p i).trans_le (min_le_left _ _)
  · exact fun p i => (m p i).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  · exact fun p i => (m p i).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  intro u p h
  obtain ⟨_,k,a,b,_⟩ := ready p (h.trans ((min_le_right _ _).trans (min_le_right _ _))) h
    ((min_le_right _ _).trans (min_le_left _ _))
  exact ⟨_,k,a,b⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
