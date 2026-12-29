import LevelTariffAt
/-!
# Exact volume and mode change in a physical transfer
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
def vol (M : Shape) : ℝ := Fintype.card (Site M)

lemma volume_step (l : ℕ+) (M : Shape) : vol (fine l M) = (l.val : ℝ)^3 * vol M := by
  have e : Fintype.card (Site (fine l M)) = l.val^3 * Fintype.card (Site M) := by
    have j (N : Shape) : Fintype.card (Site N) = ∏ i, (N i).val := by simp [Site]
    rw [j,j]
    simp only [fine,PNat.mul_coe,prod_mul_distrib,prod_const,
      card_univ,show Fintype.card Axis = 3 by simp [Axis]]
  unfold vol
  rw [e]
  push_cast; rfl

lemma mode_step (l : ℕ+) (M : Shape) :
    (Fintype.card (Free l M):ℝ) = (2*(l.val:ℝ)^3+1) * vol M := by
  have e : (Fintype.card (Free l M):ℝ) = 2 * vol (fine l M) + vol M := by
    unfold vol
    rw [free_count]
    push_cast; rfl
  rw [e,volume_step]
  ring

lemma scalar {L A B : ℝ} (hl : 2 ≤ L) (u : 0 ≤ A) (v : 0 ≤ B) :
    (2*L^3+1)*(A+B) ≤ 3*L^3*(A+B) - 3*(A+L*B) := by
  have c : 4 ≤ L^3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hl 3]
  have d : 1+3*L ≤ L^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr
    (by nlinarith : 4 ≤ L^2)) (show 0 ≤ L by linarith)]
  linarith [mul_le_mul_of_nonneg_right c u,mul_le_mul_of_nonneg_right d v]

#print axioms volume_step
#print axioms mode_step
#print axioms scalar

end Drift

end YMCS.Level.PureGuard
