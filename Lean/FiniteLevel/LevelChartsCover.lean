import LevelChartsHistory
/-!
# A smaller set of representatives inside an unchanged physical window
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
structure Cover (γ : Grid D₀ θ k l.val) (P : Plan l 1)
    (ht : 0 < t) (J ρ h h₁ s δ ε K : ℝ) : Prop where
  small : h₁ ≤ h
  caps : ∀ M : Shape, Tall γ.scheme.H M → Noise.region M s ⊆ tube M (h₁/2)
  pay : ∀ j, Repeat.Later P ht J ρ h h₁ δ ε K k (betaAt γ.scheme j)

def Good (b : Link P a h s δ p w r d i) (h₁ τ : ℝ) (k : ℕ) :=
  CubeTest.Check volume b.E b.I h₁ δ (√(b.β/l.val))⁻¹ (Joint.radius b.β τ k)

open CubeTest Spread Comparison.Window
theorem cover_test {T : Field (fine l M) → ℝ} {E : Branch l M β 1 T}
    {W : Comparison.Window l M} {I : Laws (fine l M)} {G : Field (fine l M) → ℝ}
    {H C D : ℝ} (hs : 0 < s) (hd : 0 < δ)
    (inv : Slice.Admitted I.a) (live : Orbit.Live I G ρ)
    (hp : 0 < h) (inside : Inside h q) (cover : Noise.region M a ⊆ tube M (h₁/2))
    (core : Kinetic E H C (2*q) t D) (hq : 0 < q)
    (ph : Physical E W q (√s)⁻¹ δ) (sub : h₁ ≤ h)
    (ck : CubeTest.Check volume E I h₁ δ (√s)⁻¹ r) :
    Spread.Test (trimTube W h) I G ρ a s r := by
  intro V hv f frame z hz
  obtain ⟨g,u,hu,e⟩ := cover hv
  have v : Small q (lift u) := inside (hu.trans (by linarith : h₁/2 ≤ h))
  obtain ⟨Z,_⟩ := (core.matched.2.2.1 _ (small_mono v (by linarith : q ≤ 2*q))).2
  have in₀ : lift u ∈ tube M h :=
    tube_small (by rw [inverse_coords]; exact hu.trans (by linarith : h₁/2 ≤ h))
      (by rw [inverse_coords])
  have eq := trim_same (ph _ v Z) in₀
  have hs₀ := inv_pos.mpr (sqrt_pos.mpr hs)
  change value (trimTube W h) I s V G f z ≠ 0
  rw [← CubeTest.turn live.1.1 inv _ _ _ g,← e]
  have ok := FitsFrame.turn (show FitsFrame (trimTube W h) V f s ρ from frame) g
  rw [← e] at ok
  have hs₁ := CubeTest.heat_eq hs
  rw [← hs₁] at ok ⊢
  exact CubeTest.to_value eq hs₀ (div_pos hd hs₀) inv live ok (ck u hu Z) hz

#print axioms cover_test

end Charts

end YMCS.Level.PureGuard
