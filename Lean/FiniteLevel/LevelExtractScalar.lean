import LevelExtractHaar
/-!
# Only the log determinant retains information about shape in the stationary scalar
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
theorem common_log {F : Field (fine l M) → ℝ} {V : Field M} {Y : Field (fine l M)}
    (Z : Form (Slice.bare l M 1 F V Y)) (hV : V = 1) (hY : Y = 1) (pt : 0 < t) (pr : 0 < r) :
    Real.log (Comparison.common volume Z t r) =
      perSite l t r * Drift.vol M - Real.log (LinearMap.det Z.op)/2 := by
  subst V Y
  have v := Slice.normal_pos (heat 1 t)
  rw [Comparison.common,Real.log_mul (stationary_pos Z volume pt pr).ne'
    (positive_kernel _ _ _).ne',stationary Z pt pr,mode_step,at_one,one_div,
    Real.log_inv,Real.log_pow,Fintype.card_prod,show Fintype.card Axis = 3 by simp [Axis]]
  unfold perSite Drift.vol
  push_cast
  ring

def highTime (l : ℕ+) (β : ℝ) := (√(β/l.val))⁻¹
def bulk (l : ℕ+) (δ β : ℝ) := perSite l (highTime l β) (δ/highTime l β)
def curvature (b : Link P a h s δ p w r d i) :=
  let W := Classical.choose (b.core.kinetic.matched.2.2.1 (lift 0)
    (by rw [lift_zero]; exact small_one P.core.pos)).2
  Real.log (LinearMap.det W.op) / 2

theorem scalar (b : Link P a h s δ p w r d i) (hd : 0 < δ) :
    Real.log (Drift.priceAt b) = bulk l δ b.β * Drift.vol b.M - curvature b := by
  have pt := inv_pos.mpr (Real.sqrt_pos.mpr b.pos)
  unfold Drift.priceAt curvature bulk highTime
  exact common_log (V:=lift (0 : Space b.M)) (Y:=b.E.center (lift 0)) _ lift_zero (by rw [lift_zero,center_one]) pt (div_pos hd pt)

#print axioms common_log
#print axioms scalar

end Extract

end YMCS.Level.PureGuard
