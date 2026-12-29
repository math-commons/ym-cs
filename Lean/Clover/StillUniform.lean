import StillIntervals
import StillSeed
/-!
# Uniform vacuum balance on every interval of every depth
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


def Segments (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) (X : ℕ → Record) (η : ℝ) :=
  ∃ S : ℕ → ℝ, Actual P a h s δ p w r d n X S ∧
    ∀ j m, j ≤ m → m ≤ n → errorAt X S j m ≤ η * (vol (X j).shape - vol (X m).shape)

theorem uniform (P : Plan l 1) (hl : 2 ≤ l.val) (he : 0 < η)
    (ht : 0 < t) (ph : 0 < h) (hy : h ≤ P.y) (hρ : 0 < ρ) (hp : h ≤ ρ) (J : ℝ) :
    ∃ δ₀, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ → ∃ θ₀, 0 < θ₀ ∧
    ∀ {D₀ θ : ℝ} {k} (γ : Grid D₀ θ k l.val), θ ≤ θ₀ →
    ∀ n, ∀ {R : Shape3} {I : Laws (site γ.scheme R 0)}
      {a s p w r : ℝ} {d} {X : ℕ → Record},
      Recorded P a h s δ p w r d n (site γ.scheme R 0) (betaAt γ.scheme 0) k I X →
      Rows P a h s δ p w r d n X ht J ρ k → Segments P a h s δ p w r d n X η := by
  let ξ := min (1/2) (η/6)
  have pos : 0 < ξ := lt_min (by norm_num) (by positivity)
  have low : ξ ≤ 1/2 := min_le_left _ _
  have tiny : 6*ξ ≤ η := by linarith [show ξ ≤ η/6 from min_le_right _ _]
  obtain ⟨ε,bud⟩ := Source.threshold
  have pe := mul_pos pos bud.pos
  obtain ⟨h₁,q₁,y₁,p₁,start⟩ := Slope.origin_uniform P hl pe
  obtain ⟨h₂,q₂,y₂,_,p₂,more⟩ := Slope.every P hl pe ht ph hy hρ hp J
  refine ⟨min q₁ q₂,lt_min p₁ p₂,?_⟩
  intro δ hd sub
  obtain ⟨K₁,g₁,f₁⟩ := start δ hd (sub.trans (min_le_left _ _))
  obtain ⟨K,g,f₂⟩ := more δ hd (sub.trans (min_le_right _ _))
  obtain ⟨θ₀,o,c⟩ := Repeat.thermal g pe
  obtain ⟨θ₁,o₁,c₁⟩ := Repeat.thermal g₁ pe
  refine ⟨min θ₀ θ₁,lt_min o o₁,?_⟩
  intro D₀ θ k γ small n
  have hk : 1 ≤ k := by have := γ.level; omega
  have later (j : ℕ) : Slope.After P ht J ρ h h₂ δ (ξ*ε) K k (betaAt γ.scheme j) := f₂ k hk _ (PureGuard.positive γ.scheme j)
    (Repeat.charge γ j g (c θ γ.small (small.trans (min_le_left _ _))))
  have seed : Slope.Here P h₁ δ (ξ*ε) K₁ k (betaAt γ.scheme n) := f₁ h₁ y₁ le_rfl k hk _ (PureGuard.positive γ.scheme n)
    (Repeat.charge γ n g₁ (c₁ θ γ.small (small.trans (min_le_right _ _))))
  intro R I a s p w r d X f z
  obtain ⟨S,act,est⟩ := Still.all_intervals z f seed later bud pos low ph y₁ y₂ hd
  refine ⟨S,act,?_⟩
  intro j m u v
  have w := est j m u v
  rw [reserve_zero,reserve_zero,← mul_sub] at w
  have nn : 0 ≤ errorAt X S j m := abs_nonneg _
  exact w.trans (mul_le_mul_of_nonneg_right tiny
    (nonneg_of_mul_nonneg_right (nn.trans w) (by positivity : 0 < 6*ξ)))

#print axioms uniform

end Still

end YMCS.Level.PureGuard
