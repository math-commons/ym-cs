import AxialSum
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

variable {P₀ : Laws N}
  (prices : book.Balanced s₂ t L₀ T₀ n) (hi : i ≤ n) (p₀ : 0 ≤ a) (ad : a < d)
  (run : RecordedRun (Recorded t a d k book) s₁ s₂ R K t a τ cuts
    N β₀ k i v I₁ J₁ T')

def original (z₀ : ℕ → Level) (k : ℤ) :=
  Laws.start (z₀ 0).grid (z₀ 0).coupling k

def mass (book : Ledger z₀) (k : ℤ) (i : ℕ) :=
  Real.exp (book.offset i) * (original z₀ k).reference

lemma mass_pos (book : Ledger z₀) (k : ℤ) (i : ℕ) : 0 < mass book k i :=
  mul_pos (Real.exp_pos _) (Laws.reference_pos (Laws.actual_positive _ _ _))

lemma log_mass (book : Ledger z₀) (k : ℤ) (i : ℕ) :
    Real.log (mass book k i) = book.offset i + Real.log (original z₀ k).reference := by
  rw [mass,original,Real.log_mul (Real.exp_pos _).ne'
    (Laws.reference_pos (Laws.actual_positive _ _ _)).ne',Real.log_exp]

include prices hi p₀ ad run in
theorem read_loss : J₁.loss 1 = book.offset i := by
  obtain ⟨y,h,b⟩ := run.tested
  have e : v = z₀ i := congrArg Sigma.fst h
  subst v
  have f : y = book.rows i := eq_of_heq (Sigma.mk.inj h).2
  subst y
  exact identity_loss prices hi b ad run.forget.identifies.2.2.1 p₀

include prices hi p₀ ad run in
theorem read_mass : (original z₀ k).scale J₁ = mass book k i := by
  rw [Laws.scale,read_loss prices hi p₀ ad run]
  rfl

include run in
theorem live (ha : 0 < a) (ad : a < d) : J₁.live 1 := by
  obtain ⟨y,_,b⟩ := run.tested
  apply Laws.alive run.forget.identifies.2.2.1
  rw [← exp_zero (M := v.grid) t]
  exact (b .signed).1.2 _ (by simpa using ha.trans ad)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
