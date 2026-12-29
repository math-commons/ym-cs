import LevelFundScalar
/-!
# Payment from fine-grid prices for an energy-controlled phase lift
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

namespace Joint
open Metric ZeroFree
variable {R B v θ price : ℝ}
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g m b₀ : X → ℝ}
variable {m₀ : Field M → ℝ} {φ : Field M → Field (fine l M) → ℝ}
variable {δ p w r₀ ρ₁ : ℝ} {d : ℕ} {U₁ : Field (fine l M)}
variable {I₁ : Laws (fine l M)} {ψ : Field (fine l M) → ℝ} {a₀ b₁ : ℝ}
variable {κ C₁ D₁ S : ℝ}
def HasLift (p₀ : PhaseConstants) (k : ℕ) (D₁ η : ℝ) (W : Comparison.Window l M)
    (I : Laws (fine l M)) (s t β : ℝ) :=
  Lift W I s t (radius β η k) (allowance p₀ D₁ (fine l M)) p₀.κ β

theorem HasLift.funded (z : HasLift p₀ k D₁ η W₀ I₀ s t β)
    (q₀ : Ratio D₁) (hη : 0 < η) (enough : 8*η^2 ≤ p₀.K)
    (guards : Guards W₀ a s r) (rare : (law M t).real (failure M r) ≤ 1/2)
    (e : Forest.LinkBall (cappedWeight (outer a) I₀) β p₀.C (p₀.κ+2*p₀.c^2))
    (hr : 0 < r) (sub : r ≤ outer a) (inv : Slice.Admitted I₀.a)
    (hk : 0 < k) (ht₀ : 1 ≤ t) (fit : p₀.Fits k (fine l M) r β price) :
    Phase W₀ s t I₀ (zero_le_one.trans ht₀) price := by
  obtain ⟨large,q₁⟩ := effective hk fit.high hη enough fit.small
  refine Lift.step z guards rare e hr sub fit.high fit.cap fit.wide p₀.haar inv _
    large (fee l M p₀ β q₀ ht₀) ?_
  have pos : 0 ≤ p₀.exponent (fine l M) β := by
    rw [p₀.cost_eq]
    exact add_nonneg (mul_nonneg p₀.rate_nonneg (Forest.count_pos _).le)
      (mul_nonneg (by norm_num) (Real.log_nonneg fit.high))
  rw [← mul_assoc,mul_comm _ 2]
  exact (mul_le_mul_of_nonneg_right q₁ pos).trans fit.paid

#print axioms HasLift.funded

end Joint

end YMCS.Level.PureGuard
