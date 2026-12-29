import LevelOrbitMesh
import LevelEnergyEnd
/-!
# Angular phase rows on each input and the corresponding raw zero test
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
namespace AngularTest
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
def Test (ht : 0 < t) (J ρ ρ₀ w₁ τ : ℝ) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ) (d i : ℕ)
    (x y : Record) :=
  ∀ {M : Shape} {β : ℝ} {I : Laws (fine l M)} {A : Field (fine l M) → ℝ}
      {G : Dens (fine l M)} {F : Dens M}
      (B : Branch l M β 1 A) {E : Branch l M β 1 (candidate i P.t β A G)}
      {W : Comparison.Window l M},
      KernelAt P i G F B E → Physical E W (P.q/2) (√(β/l.val))⁻¹ δ →
      Fits (trimTube W h) p w a → Guards (trimTube W h) a s r →
      Back (trimTube W h) h d → ∀ ht₀ : 0 < β/l.val,
      x = ⟨fine l M,β,I⟩ → y = ⟨M,β/l.val,I.out (trimTube W h).cut ht₀.le⟩ →
      ∃ H, pays ht.le (J*k) H ∧ PhaseRows I H ρ h ∧
        Spread.Test (trimTube W h) I (readAt H ρ (3*ρ₀)) (w₁/2) s (β/l.val)
          (Joint.radius β τ k)


def Tests (ht : 0 < t) (J ρ ρ₀ w₁ τ : ℝ) (k : ℕ) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d n : ℕ) (X : ℕ → Record) :=
  ∀ i, i < n → Test ht J ρ ρ₀ w₁ τ k P a h s δ p w r d i (X i) (X (i+1))

structure Setup (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r u₀ : ℝ)
    (d m m₁ : ℕ) (t J ρ ρ₀ w₁ q₁ τ D₁ : ℝ) (p₀ : PhaseConstants) : Prop where
  ready : Orbit.Ready γ
  safe : Tent.Protected γ t
  scale : 32 ≤ l.val
  height : max m m₁ ≤ γ.scheme.H
  cut : Buffered P a h s δ p w r u₀ d m
  sizes : Orbit.Size ρ h ρ₀ w₁ q₁
  frames : Spread.CommonAt P (w₁/2) u₀ δ m₁
  budget : Spread.Rates l (Orbit.constant ρ t w₁ J) τ p₀.κ
  price : p₀.A = 1+D₁
  slope : 0 < τ
  coeff : 0 ≤ J

#print axioms Tests
#print axioms Setup

end AngularTest

end YMCS.Level.PureGuard
