import LevelMomentTree
/-!
# A tilted logarithm without either pointwise output inequality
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

structure PhaseDisk (p₀ : PhaseConstants) (k : ℕ) (W : Comparison.Window l M)
    (I : Laws (fine l M)) (s t : ℝ) where
  φ : Field M → Field (fine l M) → ℝ
  F : Field M → ℂ → ℂ
  a : Field M → ℝ
  c : Field M → ℝ
  R : ℝ
  disk : 1 < R
  liftPhase : ∀ V ∈ Noise.region M s, LiftedAt W t I V (φ V)
  diff : ∀ V ∈ Noise.region M s, DifferentiableOn ℂ (F V) (Metric.ball 0 R)
  val : ∀ V ∈ Noise.region M s, ∀ z ∈ Metric.ball (0:ℂ) R,
    Contour.tilt (prior (fine l M)) (weight W t I V) (φ V) z =
      Complex.exp (a V + z * c V + F V z)
  size : ∀ V ∈ Noise.region M s, ∃ B : ℝ,
    2*B*(1/R)^2 ≤ p₀.scale k t * (p₀.A * Forest.count M + energyWeight p₀.κ t V) ∧
    ∀ z ∈ Metric.ball (0:ℂ) R, ‖F V z‖ ≤ B

def PhaseDisk.data (z₀ : PhaseDisk p₀ k W₀ I₀ s t) : TiltData l M :=
  ⟨z₀.φ,fun V => p₀.A * Forest.count M + energyWeight p₀.κ t V,
    z₀.F,z₀.a,z₀.c,p₀.scale k t,p₀.exponent M t,z₀.R⟩


theorem PhaseDisk.phase {v : ℝ} (z₀ : PhaseDisk p₀ k W₀ I₀ s β) (inv : Slice.Admitted I₀.a)
    (fund : p₀.Fits k M s β v) (ht₀ : 0 ≤ β)
    (link : Forest.LinkBall (cappedWeight s (I₀.out W₀.cut ht₀)) β p₀.C (p₀.κ+2*p₀.c^2)) :
    Phase W₀ s β I₀ ht₀ v := by
  have disk : z₀.data.Disk W₀ I₀ s β v :=
    ⟨mul_nonneg p₀.coeff.le (sq_nonneg _),fund.small,z₀.disk,z₀.liftPhase,
      z₀.diff,z₀.val,z₀.size,fund.paid⟩
  refine disk.phase ht₀ (z₀.data.link_moment fund.wide p₀.haar link fund.high inv
    (a:=p₀.A * Forest.count M) (fun _ _ => rfl) ?_)
  change _ ≤ p₀.exponent M β
  unfold PhaseConstants.exponent Forest.treePrice Forest.slope
  linarith only [mul_nonneg p₀.lower (Forest.count_pos M).le]

#print axioms PhaseDisk.phase

end YMCS.Level.PureGuard
