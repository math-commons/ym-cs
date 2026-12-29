import PositiveRead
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

def action (n : ℕ) (t : ℝ) (v : Level) :=
  candidate n t v.coupling v.action v.rows

include h in
lemma reached_origin {a₁ : ℝ} {ha : 0 < a₁}
    (prev : Level.reached l τ h ha D K R D₀ δ₀ J₀ ρ t i v)
    {hs : 0 < σ} {L : ℝ}
    (disk : RouteDisk l τ h ha D K R D₀ δ₀ J₀ ρ t hs.le L y) :
    0 < v.coupling ∧ action i t v 1 = 0 := by
  have e := tower_properties (data prev.ends.1).2.1
  exact ⟨(Schur.history e.1).1,(disk prev).germ.eq_of_nhds.trans e.2.2.1⟩

lemma chart_read (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n)
    {Y : Laws (z₀ i).grid}
    (f : Expanded t a d k i (z₀ i) (book.rows i) (book.scalar i) Y)
    (ha : a ≤ 1) (ad : a < d) (good : Y.good)
    (origin : action i t (z₀ i) 1 = 0)
    {u : AngleSlot (z₀ i).grid → ℝ} (hu : ‖u‖ ≤ a) (j : Bool) :
    0 < weightOf j Y 1 ∧
    weightOf j Y (expPoint t u) =
      weightOf j Y 1 * Real.exp (-(action i t (z₀ i) (expPoint t u)) +
        (sumAt (book.rows i (lawOf j)) u).re) * detFactor j k (expPoint t u) := by
  have a₀ : ‖(0 : AngleSlot (z₀ i).grid → ℝ)‖ ≤ a := by
    rw [norm_zero]; exact (norm_nonneg _).trans hu
  have j₀ := f (lawOf j)
  have p := j₀.1.2 _ (a₀.trans_lt ad)
  rw [exp_zero] at p
  have zero := j₀.2.2 _ a₀
  have w := (row_read s₂.disk.data.pos (prices.1 i hi (lawOf j)) (hu.trans ha)).1
  unfold action at origin ⊢
  rw [exp_zero,w,origin,Complex.ofReal_zero,neg_zero,add_zero,Complex.exp_zero,mul_one] at zero
  rw [← read_norm good 1,← read_norm good (expPoint t u)]
  refine ⟨norm_pos_iff.mpr p,?_⟩
  rw [zero,j₀.2.2 _ hu,norm_mul,norm_mul,norm_mul,Complex.norm_exp,Complex.add_re,
    Complex.neg_re,Complex.ofReal_re,read_factor k (expPoint t u)]
  ring

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
