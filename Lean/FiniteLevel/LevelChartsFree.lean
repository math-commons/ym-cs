import LevelChartsCover
/-!
# All tilts on a history from the incoming rows alone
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
theorem protect (cap : Cover γ P ht J ρ h h₁ s δ ε K)
    (co : ChartsAt P a h s δ p w r d n X ht J ρ k)
    {I : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I X)
    (seed : Seed.At P h₁ δ ε K₁ k (betaAt γ.scheme n))
    (he : Source.Budget ε) (g : 0 ≤ K) (g₁ : 0 ≤ K₁) (hτ : 0 < τ)
    (q : 4*max K K₁ ≤ τ*ε) (hd : 0 < δ) (i : ℕ) (hi : i < n) :
    ∃ b : Link P a h s δ p w r d i, b.aligned X ∧ Good b h₁ τ k := by
  obtain ⟨b,eq,data⟩ := co.links i hi
  refine ⟨b,eq,?_⟩
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have mesh := (f.2.2.mesh (S:=γ.scheme) rfl last hi.le).2
  rw [eq.1,Nat.add_zero] at mesh
  change b.β = _ at mesh
  have pos := b.pos
  have hb := (div_pos_iff_of_pos_right (by positivity : 0 < (l.val:ℝ))).mp pos
  unfold Good
  rcases Nat.eq_zero_or_pos i with e|e
  · subst i
    have root : OriginAt k (X 0) := by rw [f.1]; exact origin_ok _
    rw [eq.1] at root
    change b.I = Laws.start _ b.β k at root
    rw [root]
    rw [Nat.sub_zero] at mesh
    rw [← mesh] at seed
    exact Source.Check.test volume (seed b.prev b.core) he g₁ hτ
      (by linarith [le_max_right K K₁]) hb (by positivity)
  have at₀ : Repeat.Later P ht J ρ h h₁ δ ε K k b.β := by rw [mesh]; exact cap.pay _
  exact Source.Check.test volume (at₀ b.prev b.core (data e).1 (data e).2) he g hτ
    (by linarith [le_max_left K K₁]) hb (by positivity)

#print axioms protect

end Charts

end YMCS.Level.PureGuard
