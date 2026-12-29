import ForwardEntry
import BallFormula
import ContrastSize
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


open Smoothing.MatrixData Criterion VacuumDensity Inputs
variable {a : ℝ} {w₀ : ℕ} {G : Dens (fine l M)} {F : Dens M} {z₀ : ℕ → Level}

def lawOf (j : Bool) : LawIndex := if j then .paired else .empty

def weightOf (j : Bool) (Y : Laws M) := if j then Y.p else Y.e

lemma read_norm {Y : Laws M} (g : Y.good) (V : Field M) (j : Bool) :
    ‖component Y (lawOf j) V‖ = weightOf j Y V := by
  cases j
  · change ‖(Y.e V : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_of_nonneg (g V).left]
    rfl
  · change ‖(Y.p V : ℂ)‖ = _
    rw [Complex.norm_real,Real.norm_of_nonneg (g V).right]
    rfl

lemma read_det (k : ℤ) (V : Field M) (j : Bool) :
    ‖detPair (leftLevel k (lawOf j)) (rightLevel k (lawOf j)) V‖ =
      if j then ‖determinant k V‖^2 else 1 := by
  cases j <;> simp [lawOf,leftLevel,rightLevel,detPair,det_negative,det_zero,sq]

lemma read_factor (k : ℤ) (V : Field M) (j : Bool) :
    ‖detPair (leftLevel k (lawOf j)) (rightLevel k (lawOf j)) V‖ =
      ‖detPair (leftLevel k (lawOf j)) (rightLevel k (lawOf j)) (1:Field M)‖ *
        Forest.detFactor j k V := by
  rw [read_det,read_det,Forest.detFactor]
  have y := norm_ne_zero_iff.mpr (show determinant k (1:Field M) ≠ 0 from by
    obtain ⟨_,_,_,_,w⟩ := WilsonFree.window_exists
    exact WilsonFree.physical_nz w (small_one w.pos) k)
  cases j
  · simp
  · simp only [if_true,norm_div,div_pow]
    rw [mul_div_cancel₀ _ (pow_ne_zero 2 y)]

lemma row_read {s : ℝ} {v : ℝ} (g : 0 < s) {F : YMCS.AnalyticHistory.Family M}
    (f : RealStored g t v F) (hu : ‖u‖ ≤ 1) :
    sumAt F 0 = 0 ∧ ∀ i, |(Scalar.value (F i) u).re| ≤ v := by
  refine ⟨sum_eq_zero fun i _ => f.1.2.1 i,fun i => ?_⟩
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← Scalar.read _ _ (unit_box hu)]
  exact (contract _ _).trans ((boundNorm _ _).trans (f.1.1 i))

end Combined

end
end YMCS.Torus.Vacuum.Slice.Continuation
