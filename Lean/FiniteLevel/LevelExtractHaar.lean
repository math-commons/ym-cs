import LevelDriftUniform
/-!
# All scalar normalization terms at the physical vacuum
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
lemma at_one (l : ℕ+) (M : Shape) (s : ℝ) :
    Slice.kernel l M s 1 1 = 1 / Slice.normal s ^ Fintype.card (Site M × Axis) := by
  have p := zero_of_jet (predict_jet (l := l) (M := M) (const_jet _))
  change Vacuum.predict l M 1 = 1 at p
  simp [Slice.kernel,Slice.std,Slice.factor,p,defect]

def perMode (t r : ℝ) := Real.log (Angular.factor volume) + 3*Real.log t +
  Real.log (YMCS.Conditioned.Z (volume : Measure Colour.Triple) r)

def perSite (l : ℕ+) (t r : ℝ) :=
  (2*(l.val:ℝ)^3 + 1)*perMode t r - 3*Real.log (Slice.normal (heat 1 t))

theorem stationary {F : Field (fine l M) → ℝ} {V : Field M} {Y : Field (fine l M)}
    (Z : Form (Slice.bare l M 1 F V Y)) (pt : 0 < t) (pr : 0 < r) :
    Real.log (stationaryFactor volume Z t r) =
      Fintype.card (Free l M)*perMode t r - Real.log (LinearMap.det Z.op)/2 := by
  have a := Angular.factor_pos volume
  have u := determinant_pos Z
  have v := Angular.mass volume pr
  rw [stationaryFactor,Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_inv,Real.log_sqrt u.le,Real.log_pow,perMode]
  push_cast
  ring

#print axioms at_one
#print axioms stationary

end Extract

end YMCS.Level.PureGuard
