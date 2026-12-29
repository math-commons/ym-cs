import PhysicalContrast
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

lemma site_count (l : ℕ+) (M : Shape) :
    (Fintype.card (Site (fine l M)) : ℝ) =
      (l.val:ℝ)^3 * Fintype.card (Site M) := by
  have count (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by simp [Site]
  rw [count,count]
  simp [fine,prod_mul_distrib,Axis]

lemma length_step (l : ℕ+) (M : Shape) (β : ℝ) :
    Fintype.card (Site (fine l M)) / β^3 =
      Fintype.card (Site M) / (β/(l.val:ℝ))^3 := by
  rw [site_count,div_pow,div_div_eq_mul_div,mul_comm]

lemma fixes_tag (h : Recorded t a d k book i v J₁) : v = z₀ i := by
  obtain ⟨_,e,_⟩ := h
  exact congrArg Sigma.fst e

def RowStep (l : ℕ+) (v w : Level) :=
  0 < w.coupling ∧ v.coupling = l.val*w.coupling ∧ boxSize v = boxSize w

lemma adjacent (r : RecordedRun (Recorded t a d k book) s₁ s₂ R K t a τ cuts
    N β₀ k (i+1) v I₁ J₁ T') :
    RowStep l (z₀ i) (z₀ (i+1)) := by
  cases r with
  | @next _ M β C A G F B I J T E W ε past p z w h c tag =>
    rw [← fixes_tag past.tested,← fixes_tag tag]
    have e : 0 < (l.val:ℝ) := by positivity
    have b := pos_of_mul_pos_left (show 0 < β*ε^2 by rw [w]; exact e) (sq_nonneg _)
    exact ⟨div_pos b e,(mul_div_cancel₀ β e.ne').symm,length_step _ _ _⟩

lemma steps (h : ∀ i ≤ n, PhysicalAt s₁ s₂ R K t a d q τ cuts k i book) :
    ∀ i < n, RowStep l (z₀ i) (z₀ (i+1)) := by
  intro i hi
  obtain ⟨_,_,_,r,_⟩ := h (i+1) hi
  exact adjacent r

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
