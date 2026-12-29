import LevelExtractEnd
/-!
# A summable comparison in units of the terminal volume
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
namespace Shells
open Extract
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
open YMCS.LatticePaths
variable {m₀ c₀ : ℕ → ℝ}
variable {f : ℕ → ℝ}
def chargeAt (g : Grid D₀ θ k l.val) (f : ℕ → ℝ) (n i : ℕ) :=
  f (n-1-i) * (g.scheme.H:ℝ)^3

theorem cost (g : Grid D₀ θ k l.val) (p : ∀ j, 0 ≤ f j) (s : Summable f) (n : ℕ) :
    ∑ i ∈ Finset.range n, chargeAt g f n i ≤ (∑' j, f j) * (g.scheme.H:ℝ)^3 := by
  unfold chargeAt
  rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine le_trans ?_ (s.sum_le_tsum (Finset.range n) (fun i _ => p i))
  exact (sum_range_reflect f n).le

theorem eventual (a : 0 < D₀) (b : 0 < θ) (e : 0 < E)
    (p : ∀ j, 0 ≤ f j) (s : Summable f) :
    ∀ᶠ k : ℕ in atTop, ∀ (g : Grid D₀ θ k l.val) (n : ℕ),
      ∑ i ∈ Finset.range n, chargeAt g f n i ≤ slackLog E k / 4 := by
  have v : 0 ≤ ∑' j, f j := tsum_nonneg p
  filter_upwards [log_room a b e _ v] with k w g n
  refine (cost g p s n).trans ?_
  change (∑' j, f j) * (Level.height D₀ θ k:ℝ)^3 ≤ _
  linarith [mul_nonneg v (show 0 ≤ (Level.height D₀ θ k:ℝ)^3 by positivity)]

#print axioms cost
#print axioms eventual

end Shells

end YMCS.Level.PureGuard
