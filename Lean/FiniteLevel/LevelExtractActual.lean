import LevelExtractIntegral
import LevelExtractLive
/-!
# Separating the relative high integral and the vacuum Hessian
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
def shell (b : Link P a h s δ p w r d i) :=
  Real.log ‖Extract.high b‖ - curvature b

theorem one (b : Link P a h s δ p w r d i)
    (hd : 0 < δ) (ph : 0 < h) (inv : Slice.Admitted b.I.a)
    (src : Drift.vacuum b.input ≠ 0) (dst : Drift.vacuum b.output ≠ 0) :
    Extract.high b ≠ 0 ∧ Drift.height b.output - Drift.height b.input =
      bulk l δ b.β * Drift.vol b.M + shell b := by
  have z := integral b hd ph inv src
  have pt := inv_pos.mpr (sqrt_pos.mpr b.pos)
  have hg : 0 < Drift.priceAt b := common_pos (formAt b) volume pt (div_pos hd pt)
  have g : Extract.high b ≠ 0 := fun q => dst (by rw [z,q,mul_zero])
  refine ⟨g,?_⟩
  rw [Drift.height,Drift.height,z,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hg,Real.log_mul (mul_ne_zero hg.ne' (norm_ne_zero_iff.mpr src))
      (norm_ne_zero_iff.mpr g),Real.log_mul hg.ne' (norm_ne_zero_iff.mpr src),
    scalar b hd,shell]
  ring

#print axioms one

end Extract

end YMCS.Level.PureGuard
