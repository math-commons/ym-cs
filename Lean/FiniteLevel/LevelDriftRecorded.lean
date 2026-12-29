import LevelDriftEntry
/-!
# Only chart data on the strict interior of the history are needed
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
variable {h₂ : ℝ} {I₁ : Laws (site γ.scheme R 0)}
def Rows (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) (X : ℕ → Record)
    (ht : 0 < t) (J ρ : ℝ) (k : ℕ) :=
  ∀ i, i < n → ∃ b : Link P a h s δ p w r d i,
    b.aligned X ∧ (0 < i → Charts.Row b ht J ρ k)

theorem recorded (co : Rows P a h s δ p w r d n X ht J ρ k)
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I₁ X)
    (seed : Slope.Here P h₁ δ (ξ*ε) K₁ k (betaAt γ.scheme n))
    (later : ∀ j, Slope.After P ht J ρ h h₂ δ (ξ*ε) K k (betaAt γ.scheme j))
    (he : Source.Budget ε) (pos : 0 < ξ) (low : ξ ≤ 1/2)
    (ph : 0 < h) (h₀ : 0 < h₁) (hy : 0 < h₂) (g : 0 ≤ K) (g₁ : 0 ≤ K₁)
    (hd : 0 < δ) (i : ℕ) (hi : i < n) :
    ∃ b : Link P a h s δ p w r d i, b.aligned X ∧
      Entry l ξ δ (max K K₁) k (X i) (X (i+1)) (priceAt b) := by
  obtain ⟨b,eq,data⟩ := co i hi
  refine ⟨b,eq,?_⟩
  have last : AtMesh γ.scheme R 0 (X n) := by rw [f.2.1]; exact ⟨rfl,rfl⟩
  have mesh := (f.2.2.mesh (S:=γ.scheme) rfl last hi.le).2
  rw [eq.1,Nat.add_zero] at mesh
  change b.β = _ at mesh
  have inv := f.admitted hi.le
  rw [eq.1] at inv
  rw [eq.1,eq.2]
  rcases Nat.eq_zero_or_pos i with e|e
  · subst i
    have root : OriginAt k (X 0) := by rw [f.1]; exact origin_ok _
    rw [eq.1] at root
    change b.I = Laws.start _ b.β k at root
    rw [Nat.sub_zero] at mesh
    rw [← mesh] at seed
    apply entry b γ.dil pos low he hd ph h₀ inv g₁ (le_max_right _ _)
    rw [root]
    exact seed b.prev b.core
  have at₀ : Slope.After P ht J ρ h h₂ δ (ξ*ε) K k b.β := by rw [mesh]; exact later _
  exact entry b γ.dil pos low he hd ph hy inv g (le_max_left _ _)
    (at₀ b.prev b.core (data e).1 (data e).2)

#print axioms recorded

end Drift

end YMCS.Level.PureGuard
