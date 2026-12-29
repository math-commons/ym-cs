import LevelChosenRun
/-!
# Only the positive-depth analytic bounds are requested on the selected steps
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
namespace Chosen
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
variable (b₁ : Link P a h s δ p w r d i)

def Link.localTest (ε K : ℝ) (k : ℕ) :=
  Source.Check ε K k b₁.E b₁.I h δ (√(b₁.β/l.val))⁻¹

def Link.nz (τ : ℝ) (k : ℕ) :=
  CubeTest.Check volume b₁.E b₁.I h δ (√(b₁.β/l.val))⁻¹ (Joint.radius b₁.β τ k)

def Later (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) (X : ℕ → Record) (ε K : ℝ) (k : ℕ) :=
  ∀ i, i < n → ∃ b : Link P a h s δ p w r d i,
    b.aligned X ∧ (0 < i → b.localTest ε K k)

def Safe (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) (X : ℕ → Record) (τ : ℝ) (k : ℕ) :=
  ∀ i, i < n → ∃ b : Link P a h s δ p w r d i, b.aligned X ∧ b.nz τ k

theorem Link.protect (h₁ : b₁.localTest ε K k) (he : Source.Budget ε)
    (g : 0 ≤ K) (f : 0 < τ) (q : 4*K ≤ τ*ε) (hd : 0 < δ) : b₁.nz τ k := by
  have y := b₁.pos
  have hb : 0 < b₁.β := (div_pos_iff_of_pos_right (by positivity : 0 < (l.val:ℝ))).mp y
  exact Source.Check.test volume h₁ he g f q hb (by positivity)

theorem Later.tracked (f : Later P a h s δ p w r d n X ε K k) :
    Tracked P a h s δ p w r d n X := by
  intro i hi
  obtain ⟨t,j,_⟩ := f i hi
  exact ⟨t,j⟩

#print axioms Link.protect
#print axioms Later.tracked

end Chosen

end YMCS.Level.PureGuard
