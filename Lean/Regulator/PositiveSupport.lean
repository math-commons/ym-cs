import PositiveChartRead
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

lemma on_representative {F : Field M → ℝ} {u : Field M} {A : ℝ}
    (g : Frames M) (w : ReadsOn F j₁ k β η T₀ (rotate g u) A)
    (a : F (rotate g u) = F u) : ReadsOn F j₁ k β η T₀ u A := by
  obtain ⟨V,R,b,e,x,f⟩ := w
  exact ⟨V,R,b,e.trans (energy_rotated g u),x,a.symm.trans f⟩

/-- The same action on the whole support and on the inner product
of balls. The frame can depend on the field in the first assertion. -/
structure Representation (F : Field M → ℝ) (j : Bool) (k : ℤ) (t b β η C : ℝ)
    (A : Field M → ℝ) : Prop where
  pos : 0 < F 1
  entire : ∀ U, F U ≠ 0 →
    ∃ V ∈ patch M t b, energy V = energy U ∧ ReadsOn F j k β η C U (A V)
  small : ∀ U ∈ patch M t b, ReadsOn F j k β η C U (A U)

theorem representation (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n) (p : 0 < i)
    (loc : Localized t a b d k book i v Y₀)
    (ha : a ≤ 1) (ad : a < d) (res : Reserve t a b c r s₂ ε)
    (good : Y₀.good) (reg : Y₀.Regular) (dom : ∀ V, Y₀.p V ≠ 0 → Y₀.e V ≠ 0)
    (origin : action i t v 1 = 0) (pos : 0 < v.coupling)
    (small : Inside t b η) (j : Bool) :
    Representation (weightOf j Y₀) j k t b v.coupling η T₀
      (normalizedAction v.coupling (action i t v)) := by
  rcases loc with ⟨e,_⟩|⟨live,Y₁,ag,yg,tag⟩
  · omega
  have e := fun V h => patch_read prices hi tag ha ad res.stays yg good ag origin pos
    small (V₀ := V) h j
  have h₀ : (1:Field v.grid) ∈ patch _ t b :=
    ⟨0,by simpa using (res.live.trans res.strict).le,exp_zero _⟩
  refine ⟨(e 1 h₀).1,?_,fun V h => (e V h).2⟩
  intro U y
  have w : Y₀.e U ≠ 0 := by
    cases j
    · exact y
    · exact dom _ y
  obtain ⟨g,m⟩ := enter_iff.mp (live U (Or.inr w))
  exact ⟨_,m,energy_rotated _ _,on_representative g (e _ m).2 (weight_frame good reg g j)⟩

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
