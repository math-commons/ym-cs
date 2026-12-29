import LevelTentHistory
/-!
# Physical transfer test with no separate cap growth estimate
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
structure LocalInput (γ : Grid D₀ θ k l.val) (Q : Shape3 → Prop)
    (P : Plan l 1) (a h s δ p w r u₀ : ℝ) (d b₀ : ℕ)
    (ht : 0 < t) (J ρ q : ℝ) (p₀ : PhaseConstants) (E : ℝ)
    (n : ℕ) (Y : Shape3 → ℕ → Record) (L b : ℝ) : Prop where
  shapes : Standard Q
  depth : 0 < n
  history : ∀ R, Q R → ∃ I, Recorded P a h s δ p w r d n (site γ.scheme R 0)
    (betaAt γ.scheme 0) k I (Y R)
  real : ∀ R, Q R → Anchors P ht J ρ h u₀ r b₀ k q n (Y R)
  logs : ∀ R, Q R → LocalDisks p₀ k P a h s δ p w r d n (Y R)
  vacuum : ∀ R, Q R → vacuumSize (Y R n) ≤ exp (baseline L b R + slackLog E k / 2)
  signed : exp (baseline L b big - slackLog E k) ≤ ‖capTrace s (Y big n)‖

def LocalTest (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r u₀ : ℝ)
    (d b₀ : ℕ) (ht : 0 < t) (J ρ q : ℝ) (p₀ : PhaseConstants) (E : ℝ) (n : ℕ) :=
  ∃ Q Y L b, LocalInput γ Q P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n Y L b ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*k)) ∧
    (Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*k))


theorem LocalTest.link (c : Buffered P a h s δ p w r u₀ d m)
    (rates : Rates P h ρ J t η ξ p₀) (guard : Protected γ t) (height : m ≤ γ.scheme.H)
    (test : LocalTest γ P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n) :
    LinkTest γ P a h s δ p w r u₀ d b₀ ht J ρ q p₀ E n := by
  obtain ⟨Q,Y,L,b,data,rest⟩ := test
  refine ⟨Q,Y,L,b,⟨data.shapes,data.depth,data.history,?_,data.logs,data.vacuum,data.signed⟩,rest⟩
  intro R e
  obtain ⟨I,y₀⟩ := data.history R e
  exact (data.real R e).outputs c rates guard height y₀

#print axioms LocalTest.link

end Tent

end YMCS.Level.PureGuard
