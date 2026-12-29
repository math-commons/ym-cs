import LevelChosenLater
/-!
# The first analytic check follows from the start law and selected history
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
def OriginAt (k : ℕ) (x : Record) := x.law = Laws.start _ x.coupling k

lemma origin_ok (k : ℕ) : OriginAt k (startRecord l n M β k) := rfl

theorem initial {b₁ : Link P a h s δ p w r d 0} (j : b₁.aligned X)
    (root : OriginAt k (X 0)) (test : Seed.At P h δ ε K k (X 0).coupling) :
    b₁.localTest ε K k := by
  rw [j.1] at root test
  change b₁.I = Laws.start _ b₁.β k at root
  unfold Link.localTest
  rw [root]
  exact test b₁.prev b₁.core

variable {K₁ : ℝ}
theorem Later.protect (f : Later P a h s δ p w r d n X ε K k)
    (root : OriginAt k (X 0)) (test : Seed.At P h δ ε K₁ k (X 0).coupling)
    (he : Source.Budget ε) (g : 0 ≤ K) (g₁ : 0 ≤ K₁) (hτ : 0 < τ)
    (q : 4*max K K₁ ≤ τ*ε) (hd : 0 < δ) : Safe P a h s δ p w r d n X τ k := by
  intro i hi
  obtain ⟨b,j,e⟩ := f i hi
  refine ⟨b,j,?_⟩
  rcases Nat.eq_zero_or_pos i with u|u
  · subst i
    exact b.protect (initial j root test) he g₁ hτ (by linarith [le_max_right K K₁]) hd
  exact b.protect (e u) he g hτ (by linarith [le_max_left K K₁]) hd

#print axioms initial
#print axioms Later.protect

end Chosen

end YMCS.Level.PureGuard
