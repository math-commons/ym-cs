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

variable {H' : Stages z₀} (data₁ : Refined book h t C₂ n H')
    (pay : book.Balanced s₂ t L₀ T₀ n) (p : 0 < t)

def loci (book : Ledger z₀) (H : Stages z₀) : ∀ i, Set (RealAngles (z₀ i).grid) :=
  Nat.rec (motive := fun i => Set (RealAngles (z₀ i).grid))
    {u | Scalar.fitsUnit u ∧ discrepancy (book.rows 0) u = 0}
    (fun i prev => {u | ∃ v ∈ prev, ReadsPoint (book.W i) u v ∧
      discrepancy (book.rows (i+1)) u =
        discrepancy (book.rows i) v + discrepancy (centered (H i)) u})

include pay data₁ p in
lemma recursion {i : ℕ} (hi : i < n)
    {u : AngleSlot (z₀ (i+1)).grid → ℝ} {v : AngleSlot (z₀ i).grid → ℝ}
    (m : ReadsPoint (book.W i) u v) :
    discrepancy (book.rows (i+1)) u =
      discrepancy (book.rows i) v + discrepancy (output (book.g i) (book.rows i)) u := by
  have e (j) : sumAt (book.rows (i+1) j) u = sumAt (book.rows i j) v +
      sumAt (output (book.g i) (book.rows i) j) u := by
    have w := value_plus (book.W i) (book.rows i j) (output (book.g i) (book.rows i) j) m
    rw [at_center _ _ ((data₁ i hi).1.fixes p) (pay.1 i hi.le j).1.2.1,zero_add] at w
    exact w
  unfold discrepancy
  simp_rw [e]
  exact delta_add (fun j => sumAt (book.rows i j) v)
    (fun j => sumAt (output (book.g i) (book.rows i) j) u)

include pay data₁ p in
theorem loci_near (i : ℕ) (hi : i ≤ n) : loci book H' i ∈ 𝓝 0 := by
  induction i with
  | zero =>
    filter_upwards [Propagation.boxes] with u h
    change Scalar.fitsUnit u ∧ discrepancy (0 : Rows (z₀ 0).grid) u = 0
    exact ⟨h,by simp [discrepancy,delta,sumAt,← Scalar.read _ _ h]⟩
  | succ i ih =>
    have q : ∀ᶠ u in 𝓝 0, u ∈ loci book H' i := ih (Nat.le_of_succ_le hi)
    filter_upwards [(data₁ i hi).1.read p q,(data₁ i hi).2.2.2] with u f z
    obtain ⟨v,m,h⟩ := f
    exact ⟨v,h,m,(recursion data₁ pay p hi m).trans (congrArg (_ + ·) z)⟩

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
