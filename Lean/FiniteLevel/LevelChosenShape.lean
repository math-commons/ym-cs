import LevelChosenInput
/-!
# The first step has no remaining angular hypothesis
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
namespace Chosen
open Orbit
open Tent
variable {L₀ θ₀ ρ₀ q₁ w₁ D₂ : ℝ} {m₁ : ℕ}
variable {src : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀}
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible
variable {K₁ : ℝ}
open Joint
theorem one_shape (src : Setup γ P a h s δ p w r u₀ d m L₀ z t J ρ η ξ σ p₀ D₁ τ E)
    (cfg : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀)
    (first : ModeTest.First ht J ρ h) (he : Source.Budget ε)
    (g₀ : 0 ≤ K) (g₁ : 0 ≤ K₁) (paid : 4*max K K₁ ≤ τ*ε) (hd : 0 < δ)
    (seed : Seed.At P h δ ε K₁ k (betaAt γ.scheme n))
    (data : Chosen.Input γ Q P a h s δ p w r d ht J ρ ε K E n Y L b)
    (init : Initial p₀ γ u₀ n) (R : Shape3) (ok : Q R) :
    BeforePrice γ R s h σ d n (Y R) ∧
      capMass s (Y R n) ≤ vacuumSize (Y R n) * exp (p₀.C * (216*(γ.scheme.H:ℝ)^3)) := by
  obtain ⟨I,f⟩ := data.history R ok
  have sz := data.shapes.size ok
  have rows := data.real R ok
  have out := (rows.anchors src.moves src.wide f).outputs src.cuts src.rates src.safe src.funds.height f
  have links (i) (hi : i < n) : Links p₀ (outer u₀) (Y R i) := by
    by_cases h₀ : i = 0
    · rw [h₀,f.1]
      exact init R sz
    exact input_links rows src.cuts src.nest src.rates src.safe src.ready src.funds.height
      src.out sz f (Nat.pos_of_ne_zero h₀) hi.le
  have root : OriginAt k (Y R 0) := by rw [f.1]; exact origin_ok _
  have last : AtMesh γ.scheme R 0 (Y R n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have mesh := (f.2.2.mesh (S:=γ.scheme) rfl last (Nat.zero_le n)).2
  rw [Nat.sub_zero,Nat.add_zero] at mesh
  rw [← mesh] at seed
  have safe := (data.modes R ok).protect root seed he g₀ g₁ src.slope paid hd
  have ph : Selected P a h s δ p w r σ d n (Y R) := by
    intro i hi
    obtain ⟨b₁,eq,free⟩ := safe i hi
    have lifted := b₁.lift cfg first (data.later R ok) f hi eq free
    exact ⟨b₁,eq,b₁.funded lifted src.ratio src.slope src.room src.cuts src.nest
      src.funds src.out src.input f sz links hi eq⟩
  have e := Chosen.compare src.cuts src.bill src.rates.base src.ready src.funds src.out sz f out ph
  exact ⟨e.1,e.2 data.depth⟩

#print axioms one_shape

end Chosen

end YMCS.Level.PureGuard
