import PositiveInside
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


open Forest (rowCost count LinkBall)
variable {η r₁ B C₄ c₀ t₀ s₀ : ℝ} {j₁ : Bool}
variable {F : Field M → ℝ} {P₁ A₁ : Field M → ℝ} {C₀ : Schur.Cov M}
variable {α₀ : ℝ} {ha : 0 < α₀} {W : ∀ i, Sub (z₀ i) (z₀ (i+1))}

def Lower (M : Shape) (t b z : ℝ) (A : Field M → ℝ) :=
  ∀ V ∈ patch M t b, z * energy V ≤ A V

theorem Representation.link
    (w : Representation F j₁ k t b β η C₄ (normalizedAction β P₁))
    (d : WilsonFree.Window r₁ B ρ η)
    (p : 0 < β) (pos : 0 < y) (u : 0 ≤ K)
    (old : Solved τ M β C₀ A₁) (pr : Proxy h.le K y β A₁ P₁)
    (j : β⁻¹ ≤ 1/2) (k₀ : 4/Real.sqrt β ≤ y)
    (inside : ∀ V : Field M, (∀ e, defect (V e) ≤ β⁻¹) →
      V ∈ patch M t b ∧ lift (Vacuum.coord V) = V)
    (lower : Lower M t b z (normalizedAction β P₁)) :
    LinkBall F β (linkCost k r₁ B ρ C₄ y K) z where
  inside := w.inner (h := h) d p pos old pr j k₀ inside
  upper U live := by
    obtain ⟨V,g,f,a⟩ := w.entire U live
    have q := lower _ g
    rw [f] at q
    obtain ⟨x,i,r₀⟩ := a.expansion d
    rw [i,gauge,mul_assoc,← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ w.pos.le
    rw [Real.exp_le_exp,linkCost]
    have y₀ := mul_nonneg (mul_nonneg (sq_nonneg (4/y)) u) (Forest.count_pos M).le
    linarith only [(abs_le.mp r₀).2,mul_le_mul_of_nonneg_left q p.le,y₀]

def InnerReady (t b β y : ℝ) :=
  0 < β ∧ β⁻¹ ≤ 1/2 ∧ 4/Real.sqrt β ≤ y ∧
    ∀ {M : Shape} (V : Field M), (∀ e, defect (V e) ≤ β⁻¹) →
      V ∈ patch M t b ∧ lift (Vacuum.coord V) = V

theorem inner_eventually (p : 0 < t) (hb : 0 < b) (py : 0 < y) :
    ∀ᶠ β : ℝ in atTop, ∀ B ≥ β, InnerReady t b B y :=
  (eventually_atTop.1 (inner_domain p hb py)).elim fun C e =>
    (eventually_ge_atTop C).mono fun _ a _ i => e _ (a.trans i)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
