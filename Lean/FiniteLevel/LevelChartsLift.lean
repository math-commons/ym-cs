import LevelChartsAngular
/-!
# Lifting the physical phase from the two rows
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
namespace Charts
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
theorem lifted (cap : Cover γ P ht J ρ h h₁ s δ ε K)
    (b₁ : Link P a h s δ p w r d i) (cfg : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀)
    (first : ModeTest.First ht J ρ h) (later : ModeTest.Later ht J ρ h k n X)
    {I : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I X)
    (hi : i < n) (eq : b₁.aligned X) (ok : Good b₁ h₁ τ k) :
    Joint.HasLift p₀ k D₁ τ (trimTube b₁.W h) b₁.I s (b₁.β/l.val) b₁.β := by
  obtain ⟨H,j,rep,free⟩ := angular cap b₁ cfg first later f hi eq ok
  rcases b₁ with ⟨M,β,I,C,A,G,F,B,E,W,prev,core,window,fit,guard,back,pos⟩
  obtain ⟨x,y⟩ := eq
  simp only [Link.input,Link.output] at x y ⊢
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have in₀ := f.2.2.mesh (S:=γ.scheme) rfl last hi.le
  have out₀ := f.2.2.mesh (S:=γ.scheme) rfl last hi
  have width := cfg.ready.mesh cfg.safe cfg.scale in₀ (by omega)
  have tall : Tall (max m m₁) (X (i+1)).shape := by
    rw [out₀.1]; exact tall_site cfg.height _ _
  have inv := f.admitted hi.le
  rw [x] at width inv
  rw [y] at tall
  have frame := cfg.frames (B:=B) (F:=F)
    (fun i => (le_max_right _ _).trans (tall i))
    (fun i => (le_max_left _ _).trans (tall i))
    cfg.cut core (inv_pos.mpr (sqrt_pos.mpr pos)) window guard back (β/l.val)
  obtain ⟨N,wide,period⟩ := width
  have hb := (div_pos_iff_of_pos_right (show 0 < (l.val:ℝ) by exact_mod_cast l.prop)).mp pos
  exact cfg.sizes.lift ht cfg.coeff j rep inv (n:=N) wide period frame free cfg.budget cfg.price
    hb cfg.slope (by have := γ.level; omega)

#print axioms lifted

end Charts

end YMCS.Level.PureGuard
