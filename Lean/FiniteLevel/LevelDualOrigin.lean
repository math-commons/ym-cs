import LevelDualCheck
/-!
# Testing logarithm rows along the actual physical history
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
namespace AnalyticTest
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
def Test (ε K : ℝ) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ) (d i : ℕ)
    (x y : Record) :=
  ∀ {M : Shape} {β : ℝ} {I : Laws (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {F : Dens M}
      (B : Branch l M β 1 A) {E : Branch l M β 1 (candidate i P.t β A G)}
      {W : Comparison.Window l M},
      KernelAt P i G F B E → Physical E W (P.q/2) (√(β/l.val))⁻¹ δ →
      Fits (trimTube W h) p w a → Guards (trimTube W h) a s r →
      Back (trimTube W h) h d → ∀ ht₀ : 0 < β/l.val,
      x = ⟨fine l M,β,I⟩ → y = ⟨M,β/l.val,I.out (trimTube W h).cut ht₀.le⟩ →
      Source.Check ε K k E I h δ (√(β/l.val))⁻¹


def Tests (ε K : ℝ) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → Test ε K k P a h s δ p w r d i (X i) (X (i+1))



theorem Tests.ok (t₀ : Tests ε K k P a h s δ p w r d n X)
    (he : Source.Budget ε) (g : 0 ≤ K) (f : 0 < τ) (q : 4*K ≤ τ*ε)
    (hd : 0 < δ) : ModeTest.Tests τ k P a h s δ p w r d n X := by
  intro i hi M β I A G F B E W core window fit guard back pos x y
  have hb : 0 < β := by
    have j := (lt_div_iff₀ (show (0:ℝ) < l.val by positivity)).mp pos
    simpa using j
  exact (t₀ i hi B (F:=F) core window fit guard back pos x y).test volume he g f q hb
    (by positivity)

#print axioms Tests.ok

end AnalyticTest

end YMCS.Level.PureGuard
