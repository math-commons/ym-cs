import LevelChartsShape
/-!
# The joint trial from chart estimates alone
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
open Joint
theorem price (g : Setup γ P a h s δ p w r u₀ d m L₀ z t J ρ η ξ σ p₀ D₁ τ E)
    (cap : Cover γ P ht J ρ h h₁ s δ ε K)
    (cfg : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀)
    (first : ModeTest.First ht J ρ h) (he : Source.Budget ε)
    (g₀ : 0 ≤ K) (g₁ : 0 ≤ K₁) (paid : 4*max K K₁ ≤ τ*ε) (hd : 0 < δ)
    (seed : Seed.At P h₁ δ ε K₁ k (betaAt γ.scheme n))
    (data : Charts.Input γ Q P a h s δ p w r d ht J ρ E n Y L b)
    (init : Initial p₀ γ u₀ n) :
    Centered γ Q s h σ d n Y (baseline L b) (slackLog E k) := by
  refine ⟨data.shapes,fun R e => (one_shape g cap cfg first he g₀ g₁ paid hd seed data init R e).1,g.budget.room,
    (baseline_five L b).le,(baseline_eight L b).le,?_,data.signed⟩
  intro R e
  refine (one_shape g cap cfg first he g₀ g₁ paid hd seed data init R e).2.trans ((mul_le_mul_of_nonneg_right
    (data.vacuum R e) (exp_pos _).le).trans ?_)
  rw [← exp_add,exp_le_exp]
  linarith only [g.budget.overhead]

theorem trial (g : Setup γ P a h s δ p w r u₀ d m L₀ z t J ρ η ξ σ p₀ D₁ τ E)
    (j₀ : Joined γ s h σ d) (fee : 49 ≤ p₀.C) (sm : p₀.κ+2*p₀.c^2 ≤ 1/2)
    (cap : Cover γ P ht J ρ h h₁ s δ ε K)
    (cfg : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀)
    (first : ModeTest.First ht J ρ h) (he : Source.Budget ε)
    (g₀ : 0 ≤ K) (g₁ : 0 ≤ K₁) (paid : 4*max K K₁ ≤ τ*ε) (hd : 0 < δ)
    (seed : ∀ᶠ β : ℝ in atTop, Seed.At P h₁ δ ε K₁ k β) :
    ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
      ∃ e : Trial l k, Shared e V ∧
        ((∃ᶠ n in atTop, Charts.Criteria γ P a h s δ p w r d ht J ρ E n) →
          Constructed k ∧ (e.sees → GapAt k (2*k))) := by
  obtain ⟨V,hV,obs,e,share,_,gap⟩ := j₀
  refine ⟨V,hV,obs,e,share,fun tests =>
    gap ((tests.and_eventually ((Joint.initial γ g.cuts.pos fee sm).and ((growing γ).eventually seed))).mono ?_)⟩
  rintro n ⟨⟨Q,Y,F,b,data,ceiling,five,eight⟩,init,check⟩
  exact (price g cap cfg first he g₀ g₁ paid hd check data init).shapes_test ceiling five eight

#print axioms price
#print axioms trial

end Charts

end YMCS.Level.PureGuard
