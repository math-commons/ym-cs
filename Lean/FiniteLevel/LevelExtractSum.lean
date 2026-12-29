import LevelExtractCell
/-!
# A common bulk price and an exact remainder on every history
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
def scalarSum (l : ℕ+) (B : Schedule) (δ : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, tax l B δ n i

def residual (l : ℕ+) (B : Schedule) (δ : ℝ) (n : ℕ) (Y : Shape3 → ℕ → Record) (R : Shape3) :=
  Drift.height (Y R 0) + ∑ i ∈ Finset.range n, rest l B R δ n (Y R) i

theorem total (l : ℕ+) (B : Schedule) (δ : ℝ) (n : ℕ) (Y : Shape3 → ℕ → Record) (R : Shape3) :
    Drift.height (Y R n) = residual l B δ n Y R + scalarSum l B δ n * FiveBox.vol R := by
  unfold residual rest scalarSum
  rw [sum_sub_distrib,sum_range_sub (fun i => Drift.height (Y R i)),sum_mul]
  ring

def startLog (M : Shape) (k : ℕ) := Real.log ‖determinant k (1:Field M)‖

theorem start (f : Recorded P a h s δ p w r d n (site γ.scheme R 0)
      (betaAt γ.scheme 0) k I₁ X) :
    Drift.height (X 0) = startLog (site γ.scheme R n) k := by
  have bottom : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have j := (f.2.2.mesh (S:=γ.scheme) rfl bottom (Nat.zero_le n)).1
  have root : OriginAt k (X 0) := by rw [f.1]; exact origin_ok _
  rw [Drift.height,Drift.vacuum,root]
  change Real.log ‖Torus.density (X 0).coupling k (1:Field (X 0).shape)‖ = _
  rw [Torus.density,WilsonBall.gauge_one,Complex.ofReal_one,one_mul]
  simp only [Nat.sub_zero,Nat.add_zero] at j
  exact congrArg (fun M => startLog M k) j

#print axioms total
#print axioms start

end Extract

end YMCS.Level.PureGuard
