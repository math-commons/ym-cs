import LevelExtractScalar
/-!
# The remaining high correction is the actual conditioned integral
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
variable (b : Link P a h s δ p w r d i)

def formAt (b : Link P a h s δ p w r d i) :=
  Classical.choose (b.core.kinetic.matched.2.2.1 (lift 0)
    (by rw [lift_zero]; exact small_one P.core.pos)).2

def high (b : Link P a h s δ p w r d i) :=
  let q := highTime l b.β
  Comparison.relative volume (formAt b) q (δ/q) b.I.a

theorem integral (hd : 0 < δ) (ph : 0 < h)
    (inv : Slice.Admitted b.I.a) (nz : Drift.vacuum b.input ≠ 0) :
    Drift.vacuum b.output = (Drift.priceAt b:ℂ) * Drift.vacuum b.input * high b := by
  have sm : Small (P.q/2) (lift (0 : Space b.M)) := by
    rw [lift_zero]
    exact small_one (half_pos P.core.pos)
  have in₀ : lift (0 : Space b.M) ∈ tube b.M h :=
    tube_small (by rw [inverse_coords,norm_zero]; exact ph.le) (by rw [inverse_coords])
  have j := trim_same (b.window _ sm (formAt b)) in₀
  have pt := inv_pos.mpr (sqrt_pos.mpr b.pos)
  have aa : b.I.a (b.E.center (lift 0)) = Drift.vacuum b.input := by rw [lift_zero,center_one]; rfl
  have z := CubeTest.ratio volume j pt (div_pos hd pt) inv.meas (by rw [aa]; exact nz)
  have e : b.I.a ∘ Vacuum.project l b.M = b.I.a := by
    funext X
    simp only [Function.comp_apply,Vacuum.project,inv.inv]
  have ex : (trimTube b.W h).cut.applyK (b.β/l.val) b.I.a (lift 0) =
      Drift.vacuum b.output := by rw [lift_zero]; rfl
  rw [e,aa,CubeTest.heat_eq b.pos,ex] at z
  exact z

#print axioms integral

end Extract

end YMCS.Level.PureGuard
