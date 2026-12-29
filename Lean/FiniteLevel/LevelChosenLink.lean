import LevelSeedReady
/-!
# Remembering the selected transfer kernel and its incoming action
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
structure Link (P : Plan l 1) (a h s δ p w r : ℝ) (d i : ℕ) where
  M : Shape
  β : ℝ
  I : Laws (fine l M)
  C : Schur.Cov (fine l M)
  A : Field (fine l M) → ℝ
  G : Dens (fine l M)
  F : Dens M
  B : Branch l M β 1 A
  E : Branch l M β 1 (candidate i P.t β A G)
  W : Comparison.Window l M
  prev : P.Has i (fine l M) β C A G
  core : KernelAt P i G F B E
  window : Physical E W (P.q/2) (√(β/l.val))⁻¹ δ
  fit : Fits (trimTube W h) p w a
  guard : Guards (trimTube W h) a s r
  back : Back (trimTube W h) h d
  pos : 0 < β/l.val

variable (b₁ : Link P a h s δ p w r d i)

def Link.input : Record := ⟨fine l b₁.M,b₁.β,b₁.I⟩
def Link.output : Record := ⟨b₁.M,b₁.β/l.val,b₁.I.out (trimTube b₁.W h).cut b₁.pos.le⟩

theorem Link.passage : Passage P a h s δ p w r d i b₁.input b₁.output :=
  .push b₁.B (F:=b₁.F) b₁.core b₁.window b₁.fit b₁.guard b₁.back b₁.pos

def Link.aligned (X : ℕ → Record) := X i = b₁.input ∧ X (i+1) = b₁.output

def Tracked (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → ∃ b : Link P a h s δ p w r d i, b.aligned X

theorem Tracked.reel (f : Tracked P a h s δ p w r d n X) : Reel P a h s δ p w r d n X := by
  intro j hj
  obtain ⟨u,x,y⟩ := f j hj
  rw [x,y]
  exact u.passage

#print axioms Tracked.reel

end Chosen

end YMCS.Level.PureGuard
