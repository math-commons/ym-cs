import PositiveCenter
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


open Forest (ReadsOn detFactor)
variable {η : ℝ} {Y₀ Y₁ : Laws v.grid} {j₁ : Bool} {V₀ : Field v.grid}

lemma weight_agree (g : Agrees t b Y₀ Y₁) (f : Y₀.good) (h : Y₁.good)
    (p : V₀ ∈ patch v.grid t b) (j : Bool) :
    weightOf j Y₀ V₀ = weightOf j Y₁ V₀ := by
  rw [← read_norm f,← read_norm h,g _ p]

lemma weight_frame (f : Y₀.good) (reg : Y₀.Regular) (g : Frames v.grid) (j : Bool) :
    weightOf j Y₀ (rotate g V₀) = weightOf j Y₀ V₀ := by
  rw [← read_norm f,← read_norm f,(Forest.component_admitted reg _).inv g V₀]

lemma patch_read (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    (stored : Recorded t a d k book i v Y₁)
    (ha : a ≤ 1) (ad : a < d) (hb : b ≤ a)
    (good : Y₁.good) (valid : Y₀.good) (agree : Agrees t b Y₀ Y₁)
    (origin : action i t v 1 = 0) (pos : 0 < v.coupling)
    (small : Inside t b η) (p : V₀ ∈ patch v.grid t b) (j : Bool) :
    0 < weightOf j Y₀ 1 ∧ ReadsOn (weightOf j Y₀) j k v.coupling η T₀ V₀
      (normalizedAction v.coupling (action i t v) V₀) := by
  obtain ⟨rows,e,x⟩ := stored
  have w : v = z₀ i := congrArg Sigma.fst e
  subst v
  have f : rows = book.rows i := eq_of_heq (Sigma.mk.inj e).2
  subst rows
  obtain ⟨u,g,rfl⟩ := p
  have v : ‖u‖ ≤ b := by simpa using g
  have h₀ : (1:Field (z₀ i).grid) ∈ patch _ t b :=
    ⟨0,by simpa using (norm_nonneg _).trans v,exp_zero _⟩
  have h₁ : expPoint t u ∈ patch (z₀ i).grid t b := ⟨u,g,rfl⟩
  obtain ⟨h₂,h₃⟩ := chart_read prices hi x ha ad good origin (v.trans hb) j
  have p₀ := weight_agree agree valid good h₀ j
  refine ⟨h₂.trans_eq p₀.symm,_,fun y => (Scalar.value (book.rows i (lawOf j) y) u).re,
    small h₁,rfl,(row_read s₂.disk.data.pos (prices.1 i hi (lawOf j))
      ((v.trans hb).trans ha)).2,?_⟩
  rw [normalizedAction,mul_div_cancel₀ _ pos.ne',weight_agree agree valid good h₁ j,p₀,h₃,
    sumAt,Complex.re_sum]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
