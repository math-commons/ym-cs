import HaarCriterion
import ShortReturn
/-!
# The relaxed Jensen test after the signed terminal comparison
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
def ShortTest (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d : ℕ) (ht : 0 < t) (J ρ σ : ℝ) (n : ℕ) :=
  ∃ Q Y, EndData γ Q P a h s δ p w r d ht J ρ n Y ∧ EndPrice Q s σ γ n Y ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2*deficit (readings s n Y) ≤ WindowTest.limit (2*k)) ∧
    (Q = Eight → 2*eightCost (readings s n Y) ≤ WindowTest.limit (2*k))

theorem short_trial (hk : 16 ≤ k) (w₀ : slack k ≤ tolerance (2*k))
    (g : Setup γ P a h s δ p w r u₀ d m L₀ z t J ρ η ξ σ p₀ D₁ τ E)
    (j₀ : Joined γ s h σ d) (fee : 49 ≤ p₀.C) (sm : p₀.κ+2*p₀.c^2 ≤ 1/2)
    (cap : Cover γ P ht J ρ h h₁ s δ ε K)
    (cfg : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀)
    (first : ModeTest.First ht J ρ h) (he : Source.Budget ε)
    (g₀ : 0 ≤ K) (g₁ : 0 ≤ K₁) (paid : 4*max K K₁ ≤ τ*ε) (hd : 0 < δ)
    (seed : ∀ᶠ β : ℝ in atTop, Seed.At P h₁ δ ε K₁ k β) :
    ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
      ∃ e : Trial l k, Shared e V ∧
        ((∃ᶠ n in atTop, ShortTest γ P a h s δ p w r d ht J ρ σ n) →
          Constructed k ∧ (e.sees → GapAt k (2*k))) := by
  obtain ⟨V,hV,obs,e,share,_,_⟩ := j₀
  have gap (a : ∃ᶠ n in atTop, Relaxed γ s h σ d n) :
      Constructed k ∧ (e.sees → GapAt k (2*k)) := by
    have j : WindowTest.Frequent γ.scheme k (2*k) :=
      a.mono fun _ f => f.actual hk w₀ g.funds.ready
    exact ⟨j.plane (by omega),trial_short (by omega) γ.dil j e⟩
  refine ⟨V,hV,obs,e,share,fun tests =>
    gap ((tests.and_eventually ((Joint.initial γ g.cuts.pos fee sm).and ((growing γ).eventually seed))).mono ?_)⟩
  rintro n ⟨⟨Q,Y,data,charge,ceiling,five,eight⟩,init,check⟩
  have f := before_terminal g cap cfg first he g₀ g₁ paid hd check data init
  have enough : 80 ≤ speed γ σ := by
    linarith only [g.budget.room.one,g.budget.room.room]
  have v₀ : ∀ R, Q R → ReadAt γ s h σ d n (readings s n Y) R := by
    intro R q
    refine ⟨Y R,?_,rfl⟩
    rcases charge with eq|direct
    · exact HaarCost.checked data.shapes enough f eq q
    exact (f R q).close (direct R q)
  refine ⟨_,ceiling,?_⟩
  rcases data.shapes with h₁|h₂
  · exact Or.inl ⟨five h₁,h₁ ▸ v₀⟩
  exact Or.inr ⟨eight h₂,h₂ ▸ v₀⟩

#print axioms short_trial

end Charts

end YMCS.Level.PureGuard

