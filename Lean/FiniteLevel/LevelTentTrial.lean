import LevelTentInput
/-!
# Joint gap and thermodynamic implication from the real anchor test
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
variable {m d n₀ j b₀ : ℕ} {v p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

variable {w ξ : ℝ}

namespace Tent
open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible

theorem local_trial (u : Joined γ s h σ d)
    (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (rates : Rates P h ρ J t η ξ p₀) (guard : Protected γ t) (ready : Ready γ h η p₀)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded k γ.scheme s σ d) (budget : CenterBudget γ σ E p₀) :
    ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
      ∃ e : Trial l k, Shared e V ∧
        ((∃ᶠ n in atTop, LocalTest γ P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n) →
          Constructed k ∧ (e.sees → GapAt k (2*k))) := by
  obtain ⟨V,hV,obs,e,share,gap⟩ := u.link (ht:=ht) c bill rates.base ready fund cost budget
  exact ⟨V,hV,obs,e,share,fun test =>
    gap (test.mono fun _ item => LocalTest.link c rates guard fund.height item)⟩

#print axioms local_trial

end Tent

end YMCS.Level.PureGuard
