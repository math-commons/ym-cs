import LevelChosenLift
/-!
# Funding only the tilt attached to a recorded step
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
open Joint

theorem Link.funded (b₁ : Link P a h s δ p w r d i)
    (z₂ : HasLift p₀ k D₁ τ (trimTube b₁.W h) b₁.I s (b₁.β/l.val) b₁.β)
    (q₀ : Ratio D₁) (hτ : 0 < τ) (enough : 8*τ^2 ≤ p₀.K)
    (b : Buffered P a h s δ p w r u₀ d m) (nest : s ≤ outer u₀)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q v)
    (output : p₀.Funded k γ.scheme s σ d) (input : p₀.Funded k γ.scheme r σ (d+1))
    {I₁ : Laws (site γ.scheme R 0)}
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I₁ X)
    (sz : faces R ≤ 648) (links : ∀ i, i < n → Links p₀ (outer u₀) (X i))
    (hi : i < n) (eq : b₁.aligned X) :
    Phase (trimTube b₁.W h) s (b₁.β/l.val) b₁.I b₁.pos.le (clockAt l d σ X (i+1)/2) := by
  rcases b₁ with ⟨M,β,I,C,A,G,F,B,E,W,prev,core,window,fit,guard,back,pos⟩
  obtain ⟨x,y⟩ := eq
  simp only [Link.input,Link.output] at x y ⊢
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have in₀ := f.2.2.mesh (S:=γ.scheme) rfl last hi.le
  have out₀ := f.2.2.mesh (S:=γ.scheme) rfl last hi
  have m₀ := on_input input sz in₀
  have m₁ := rare (fund.noise R sz _ _ _ ((f.2.2 i hi).previous rfl out₀) out₀)
  have m₂ : 1 ≤ (X (i+1)).coupling := by rw [out₀.2]; exact (output R sz _).high
  have m₃ : Tall m (X (i+1)).shape := by rw [out₀.1]; exact tall_site fund.height _ _
  have inv := f.admitted hi.le
  have link := links i hi
  rw [x] at m₀ inv link
  rw [y] at m₁ m₂ m₃
  have hk := γ.level
  unfold clockAt
  rw [y]
  exact z₂.funded q₀ hτ enough (b.inner m₃ back guard) m₁ link b.choice.inner
    (b.choice.nested.le.trans nest) inv (by omega) m₂ m₀

#print axioms Link.funded

end Chosen

end YMCS.Level.PureGuard
