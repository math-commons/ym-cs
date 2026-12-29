import LevelExtractSum
/-!
# Anchoring the affine baseline to the actual central vacuum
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
def deltaVol (R : Shape3) := FiveBox.vol R - FiveBox.vol big

theorem center {B : Schedule} (nz : Drift.vacuum (Y big n) ≠ 0)
    (hs : vacuumSize (Y big n) * exp (-E) ≤ ‖capTrace s (Y big n)‖)
    (ok : ∀ R, Q R → residual l B δ n Y R - residual l B δ n Y big -
      b*deltaVol R ≤ E/2) :
    ∃ L b₀ : ℝ, (∀ R, Q R → vacuumSize (Y R n) ≤ exp (baseline L b₀ R + E/2)) ∧
      exp (baseline L b₀ big - E) ≤ ‖capTrace s (Y big n)‖ := by
  let z := b + scalarSum l B δ n
  refine ⟨Drift.height (Y big n) - z*FiveBox.vol big,z,?_,?_⟩
  · intro R e
    by_cases u : Drift.vacuum (Y R n) = 0
    · change ‖Drift.vacuum (Y R n)‖ ≤ _
      rw [u,norm_zero]
      exact (exp_pos _).le
    apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr u)).mp
    change Drift.height (Y R n) ≤ _
    rw [baseline,total l B δ n Y R,total l B δ n Y big]
    have h := ok R e
    unfold deltaVol at h
    unfold z
    linarith
  rw [baseline,sub_add_cancel,sub_eq_add_neg,exp_add,Drift.height,
    Real.exp_log (norm_pos_iff.mpr nz)]
  exact hs

#print axioms center

end Extract

end YMCS.Level.PureGuard
