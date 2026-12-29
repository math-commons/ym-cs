import LevelDriftBudget
/-!
# Small density of the error in the ultraviolet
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
namespace Drift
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
theorem nonnegative (hx : 0 ≤ x.coupling) (pos : 0 < ξ) :
    0 ≤ reserve l ξ δ D k x := by
  unfold reserve vol unitCost
  positivity

theorem small_fee (g : Grid D₀ θ k l.val) (δ D : ℝ) (he : 0 < η) (low : 12*ξ ≤ η) :
    ∀ᶠ n in atTop, ∀ x : Record, x.coupling = betaAt g.scheme n →
      reserve l ξ δ D k x ≤ η * vol x.shape := by
  let L := 48*δ^2*D^2*(k:ℝ)^2
  filter_upwards [(growing g).eventually (eventually_ge_atTop (6*L/η))] with n h₀
  intro x ex
  have pos := PureGuard.positive g.scheme n
  have hl : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.prop
  have fee : unitCost l δ D (betaAt g.scheme n) k ≤ η/6 := by
    unfold unitCost
    rw [div_le_iff₀ (by positivity)]
    have z := (div_le_iff₀ he).mp h₀
    unfold L at z
    linarith [mul_le_mul_of_nonneg_right (le_mul_of_one_le_left pos.le hl) he.le]
  rw [reserve,ex]
  have v : 0 ≤ vol x.shape := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_right low v,mul_le_mul_of_nonneg_right fee v]

#print axioms nonnegative
#print axioms small_fee

end Drift

end YMCS.Level.PureGuard
