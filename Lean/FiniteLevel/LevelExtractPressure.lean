import LevelExtractCenter
import BulkPressure
/-!
# Removing the microscopic determinant by finite pressure
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

variable {w ξ D₁ τ : ℝ}
namespace Extract
open Drift
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
open Chosen
variable {m₂ : ℕ} {K₁ h₁ : ℝ}
variable {α₁ D : ℝ}
variable {h₂ : ℝ} {I₁ : Laws (site γ.scheme R 0)}
open Vacuum.Angular
open YMCS.LatticePaths
def charge (B : Schedule) (k n : ℕ) := k*BulkFree.pressure*(B.count n:ℝ)^3

def edge (B : Schedule) (k n : ℕ) :=
  k*200*216*(B.count n:ℝ)^3*exp (-slow*B.count n)

theorem free (B : Schedule) (k n : ℕ) (u : Standard Q) (e : Q R) :
    |startLog (site B R n) k - charge B k n * FiveBox.vol R| ≤ edge B k n := by
  have h : ∀ i, (B.count n:ℝ) ≤ (((site B R n) i).val:ℝ) := by
    intro i
    apply Nat.cast_le.mpr
    have a (j : ℕ) : B.count n ≤ (B.side n j).val :=
      Nat.le_mul_of_pos_left _ (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
    fin_cases i <;> exact a _
  have p := BulkFree.finite_pressure h
  have val : startLog (site B R n) k = k * BulkFree.freeLog (site B R n) := by
    rw [startLog,determinant,if_neg (by omega),Int.natAbs_natCast,norm_pow,
      Real.log_pow,BulkFree.freeLog]
  have v : FiveBox.vol R ≤ 216 := by linarith [u.size e,faces_vol u e]
  have z : BulkFree.volume (site B R n) = (B.count n:ℝ)^3 * FiveBox.vol R :=
    volume_box B u e n
  rw [val,charge,show (k:ℝ)*BulkFree.pressure*(B.count n:ℝ)^3 * FiveBox.vol R =
    k*(BulkFree.pressure*BulkFree.volume (site B R n)) by rw [z]; ring,
    ← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _)).trans ?_
  rw [edge,BulkFree.residual,z]
  linarith only [mul_le_mul_of_nonneg_left v (show 0 ≤
    (k:ℝ)*200*(B.count n:ℝ)^3*exp (-slow*B.count n) by positivity)]

#print axioms free

end Extract

end YMCS.Level.PureGuard
