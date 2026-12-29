import StillRecorded
/-!
# An error proportional only to the volume difference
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
namespace Still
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

theorem all_intervals (co : Rows P a h s δ p w r d n X ht J ρ k)
    (f : Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I₁ X)
    (seed : Slope.Here P h₁ δ (ξ*ε) K₁ k (betaAt γ.scheme n))
    (later : ∀ j, Slope.After P ht J ρ h h₂ δ (ξ*ε) K k (betaAt γ.scheme j))
    (he : Source.Budget ε) (pos : 0 < ξ) (low : ξ ≤ 1/2)
    (ph : 0 < h) (h₀ : 0 < h₁) (hy : 0 < h₂)
    (hd : 0 < δ) :
    ∃ S : ℕ → ℝ, Actual P a h s δ p w r d n X S ∧
      ∀ j m, j ≤ m → m ≤ n → errorAt X S j m ≤
        reserve l ξ δ 0 k (X j) - reserve l ξ δ 0 k (X m) := by
  have y := Still.recorded co f seed later he pos low ph h₀ hy hd
  let S := fun i => if hi : i < n then priceAt (Classical.choose (y i hi)) else 1
  have pay (i : ℕ) (hi : i < n) :
      Entry l ξ δ 0 k (X i) (X (i+1)) (S i) := by
    simp only [S,dif_pos hi]
    exact (Classical.choose_spec (y i hi)).2
  refine ⟨S,?_,fun _ _ u v => telescope pay u v⟩
  intro i hi
  obtain ⟨u,v,w,_⟩ := pay i hi
  exact ⟨_,(Classical.choose_spec (y i hi)).1,dif_pos hi,u,v,w⟩

#print axioms all_intervals
lemma reserve_zero (l : ℕ+) (ξ δ : ℝ) (k : ℕ) (x : Record) :
    reserve l ξ δ 0 k x = 6*ξ*vol x.shape := by
  simp [Drift.reserve,unitCost]
  ring

#print axioms reserve_zero

end Still

end YMCS.Level.PureGuard
