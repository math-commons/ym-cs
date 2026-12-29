import LevelZeroFiber
/-!
# The capped signed kernel and its real moment test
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

namespace ZeroFree
open Metric
variable {R B : ℝ}
set_option maxHeartbeats 800000 in
lemma kernel_meas (W : Comparison.Window l M) (I : Laws (fine l M)) (V : Field M) (t : ℝ) :
    AEMeasurable (weight W t I V) (prior (fine l M)) := by
  exact ((W.cut.measK t).of_uncurry_right (y:=V)).aemeasurable.mul I.ia.norm.aemeasurable

lemma kernel_nn (W : Comparison.Window l M) (I : Laws (fine l M)) (V : Field M) (t : ℝ) :
    ∀ U, 0 ≤ weight W t I V U := fun U => mul_nonneg (W.cut.nn t U V) (norm_nonneg _)

def CostAt (p₀ : PhaseConstants) (k : ℕ) (W : Comparison.Window l M)
    (I : Laws (fine l M)) (t R : ℝ) (V : Field M) :=
  ∃ (φ : Field (fine l M) → ℝ) (B : ℝ),
    LiftedAt W t I V φ ∧ AEMeasurable φ (prior (fine l M)) ∧
    (∀ z ∈ ball (0:ℂ) (2*R), Contour.tilt (prior (fine l M)) (weight W t I V) φ z ≠ 0) ∧
    RealPrice (prior (fine l M)) (weight W t I V) φ R B ∧
    4*B*(1/R)^2 ≤ p₀.scale k t * (p₀.A * Forest.count M + energyWeight p₀.κ t V)

theorem CostAt.read (p : CostAt p₀ k W₀ I₀ t R V) (hr : 1 < R) :
    ∃ (φ : Field (fine l M) → ℝ) (F : ℂ → ℂ),
    LiftedAt W₀ t I₀ V φ ∧ DifferentiableOn ℂ F (ball 0 R) ∧
    (∀ z ∈ ball (0:ℂ) R, Contour.tilt (prior (fine l M)) (weight W₀ t I₀ V) φ z =
      Complex.exp (↑(Real.log (incoming W₀ t I₀ V)) + F z)) ∧
    ∃ B : ℝ, 2*B*(1/R)^2 ≤ p₀.scale k t * (p₀.A * Forest.count M + energyWeight p₀.κ t V) ∧
      ∀ z ∈ ball (0:ℂ) R, ‖F z‖ ≤ B := by
  obtain ⟨φ,B,lifted,hm,nz,paid,size⟩ := p
  obtain ⟨F,d,q,b⟩ := paid.fiber (zero_lt_one.trans hr) (kernel_meas _ _ _ _)
    (kernel_nn _ _ _ _) hm nz
  exact ⟨φ,F,lifted,d,q,2*B,by rwa [← mul_assoc,show (2:ℝ)*2 = 4 by norm_num],b⟩

#print axioms CostAt.read

end ZeroFree

end YMCS.Level.PureGuard
