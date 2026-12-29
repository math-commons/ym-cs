import LevelShellsPower
/-!
# The fourth-power comparison without taking logs or dividing by signed quantities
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
def hdet (b : Link P a h s δ p w r d i) := LinearMap.det (formAt b).op

theorem product_test (u : Standard Q) (e : Q R)
    (ph : 0 < h) (hd : 0 < δ) (hi : i < n)
    (f : ∀ S, Q S → ∃ I, Recorded P a h s δ p w r d n (site γ.scheme S 0)
      (betaAt γ.scheme 0) k I (Y S))
    (co : ∀ S, Q S → Charts.ChartsAt P a h s δ p w r d n (Y S) ht J ρ k)
    (b z : Link P a h s δ p w r d i) (j : b.aligned (Y R)) (j₀ : z.aligned (Y big)) :
    ‖Extract.high b‖^16 * (hdet z)^(copies R) ≤
        exp (16*D) * ‖Extract.high z‖^(2*copies R) * (hdet b)^8 ↔
      shell b - FiveBox.vol R/8*shell z ≤ D := by
  obtain ⟨_,g⟩ := f R e
  obtain ⟨_,g₀⟩ := f big u.center
  have y := (cell g (co R e) u e hd ph hi b j).1
  have y₀ := (cell g₀ (co big u.center) u u.center hd ph hi z j₀).1
  exact cross (norm_pos_iff.mpr y) (norm_pos_iff.mpr y₀) (determinant_pos (formAt b))
    (determinant_pos (formAt z)) R

#print axioms product_test

end Shells

end YMCS.Level.PureGuard
