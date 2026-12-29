import LevelChartsCover
/-!
# Simultaneous choice of the finer representatives and the tilt price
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
theorem prepare (P : Plan l 1) (hl : 2 ≤ l.val) (he : 0 < ε)
    (ht : 0 < t) (ph : 0 < h) (hy : h ≤ P.y) (hy₀ : 0 < ρ) (hp : h ≤ ρ) (J : ℝ) :
    ∃ h₁ m₂ s₀ upper, 0 < h₁ ∧ h₁ ≤ h ∧ 0 < s₀ ∧ 0 < upper ∧
      ∀ δ, 0 < δ → δ ≤ upper → ∃ K θ₀, 0 ≤ K ∧ 0 < θ₀ ∧
      ∀ {D₀ θ : ℝ} {k} (γ : Grid D₀ θ k l.val), θ ≤ θ₀ → m₂ ≤ γ.scheme.H →
        ∀ s, 0 < s → s ≤ s₀ → Cover γ P ht J ρ h h₁ s δ ε K := by
  obtain ⟨w,u,p,sub,y,law⟩ := Repeat.all P hl he ht ph hy hy₀ hp J
  obtain ⟨m,z,v,path⟩ := covers p one_pos
  refine ⟨w,m,z,u,p,sub,v,y,?_⟩
  intro δ hd j
  obtain ⟨K,q,f⟩ := law δ hd j
  obtain ⟨θ₀,w₀,c⟩ := Repeat.thermal q he
  refine ⟨K,θ₀,q,w₀,?_⟩
  intro D₀ θ k g small tall s hs low
  refine ⟨sub,fun M e => (path s hs low).2.1 M (fun i => tall.trans (e i)),?_⟩
  intro i
  exact f k (by have := g.level; omega) _ (PureGuard.positive _ _)
    (Repeat.charge g i q (c θ g.small small))

#print axioms prepare

end Charts

end YMCS.Level.PureGuard
