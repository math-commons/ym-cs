import LevelMomentLevels
import LevelCenterJoint
/-!
# A single signed cube, disks, and one-sided real growth in the transfer criterion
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

def LinkTest (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r u₀ : ℝ)
    (d b₀ : ℕ) (ht : 0 < t) (J ρ q : ℝ) (p₀ : PhaseConstants) (E : ℝ) (n : ℕ) :=
  ∃ Q Y L b, LinkInput γ Q P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n Y L b ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*k)) ∧
    (Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*k))

theorem LinkTest.test (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (rates : ComparisonRates P h ρ J η p₀) (ready : Ready γ h η p₀)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded k γ.scheme s σ d) (budget : CenterBudget γ σ E p₀)
    (test : LinkTest γ P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n) :
    ShapeTest γ s h σ d n := by
  obtain ⟨_,_,_,_,data,ceiling,five,eight⟩ := test
  exact (data.price c bill rates ready fund cost budget).shapes_test ceiling five eight

open YMCS.Marked.InfiniteBox
open YMCS.Marked.FiniteLevel.MixedUV
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open YMCS.Marked.InfiniteBox.FiniteRead.Fusion
open YMCS.Marked.XJ.Match.Compatible

theorem Joined.link (u : Joined γ s h σ d)
    (c : Buffered P a h s δ p w r u₀ d m)
    (bill : Bill P h b₀ z q) (rates : ComparisonRates P h ρ J η p₀) (ready : Ready γ h η p₀)
    (fund : InnerRates γ s r σ u₀ d m b₀ z q (changeCost b₀ t J))
    (cost : p₀.Funded k γ.scheme s σ d) (budget : CenterBudget γ σ E p₀) :
    ∃ V : ℝ, 0 < V ∧ Canonical.Family l 1 (k:ℤ) V ∧
      ∃ e : Trial l k, Shared e V ∧
        ((∃ᶠ n in atTop, LinkTest γ P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n) →
          Constructed k ∧ (e.sees → GapAt k (2*k))) := by
  obtain ⟨V,hV,obs,e,share,_,gap⟩ := u
  exact ⟨V,hV,obs,e,share,fun y₀ => gap (y₀.mono fun _ z₀ =>
    z₀.test c bill rates ready fund cost budget)⟩

#print axioms LinkTest.test
#print axioms Joined.link

end YMCS.Level.PureGuard
