import LevelChartsFree
/-!
# Angular control at a representative of the capped output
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
theorem angular (cap : Cover γ P ht J ρ h h₁ s δ ε K)
    (b₁ : Link P a h s δ p w r d i) (cfg : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀)
    (first : ModeTest.First ht J ρ h) (later : ModeTest.Later ht J ρ h k n X)
    {I : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I X)
    (hi : i < n) (eq : b₁.aligned X) (ok : Good b₁ h₁ τ k) :
    ∃ H, pays ht.le (J*k) H ∧ PhaseRows b₁.I H ρ h ∧
      Spread.Test (trimTube b₁.W h) b₁.I (readAt H ρ (3*ρ₀)) (w₁/2) s (b₁.β/l.val)
        (Joint.radius b₁.β τ k) := by
  rcases b₁ with ⟨M,β,I,C,A,G,F,B,E,W,prev,core,window,fit,guard,back,pos⟩
  obtain ⟨x,y⟩ := eq
  simp only [Link.input,Link.output] at x y ⊢
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have out₀ := f.2.2.mesh (S:=γ.scheme) rfl last hi
  have tall : Tall γ.scheme.H (X (i+1)).shape := by
    rw [out₀.1]; exact tall_site le_rfl _ _
  have inv := f.admitted hi.le
  have rows := later.all first f hi
  rw [x] at rows inv
  rw [y] at tall
  change SignedInput.Rows I ht J ρ h k at rows
  obtain ⟨H,hH,e⟩ := rows
  refine ⟨H,hH,e,?_⟩
  have cost : 0 ≤ J*(k:ℝ) := mul_nonneg cfg.coeff (by positivity)
  have l₀ := cfg.sizes.live ht cost hH e
  have sm : w₁/2 ≤ 3*ρ₀ := by
    linarith only [cfg.sizes.room.away,cfg.sizes.room.pos]
  have l₁ : Orbit.Live I (readAt H ρ (3*ρ₀)) (w₁/2) := by
    obtain ⟨⟨meas,c₁,nc,x₁⟩,nz,cont⟩ := l₀
    exact ⟨⟨meas,c₁,nc,fun _ v => x₁ _ (small_mono v sm)⟩,
      fun _ v => nz _ (small_mono v sm),cont.mono (fun _ v => small_mono v sm)⟩
  have cut := cfg.cut.choice
  have cs := core.kinetic
  rw [← show 2*(P.q/2) = P.q by ring] at cs
  exact cover_test pos cut.room.high inv l₁ cut.space.pos cut.space.core
    (cap.caps M tall) cs (half_pos P.core.pos) window cap.small
    ok

#print axioms angular

end Charts

end YMCS.Level.PureGuard
