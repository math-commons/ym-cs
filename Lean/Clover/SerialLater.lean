import SerialRun
import LevelShellsCriterion
/-!
# It suffices to estimate the remaining charts on the histories used for the shell test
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
namespace Shells
open Extract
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
open Vacuum.Angular
open YMCS.LatticePaths
variable {m₀ c₀ : ℕ → ℝ}
variable {f : ℕ → ℝ}
structure LaterRate (j : ℕ) (γ : Grid D₀ θ k l.val) (Q : Shape3 → Prop)
    (P : Plan l 1) (a h s δ p w r : ℝ) (d : ℕ)
    (ht : 0 < t) (J ρ : ℝ) (E : ℝ)
    (n : ℕ) (Y : Shape3 → ℕ → Record) (Λ : ℝ) : Prop where
  shapes : Standard Q
  depth : 0 < n
  history : ∀ R, Q R → ∃ I, Recorded P a h s δ p w r d n (site γ.scheme R 0)
    (betaAt γ.scheme 0) k I (Y R)
  rows : ∀ R, Q R → ∀ i, j < i → i < n → ∃ b : Link P a h s δ p w r d i,
    b.aligned (Y R) ∧ Charts.Row b ht J ρ k
  last : ∀ R, Q R → j < n → Charts.Last P ht J ρ h k n (Y R n)
  step : ∀ R, Q R → ∀ i, i < n → ∃ b z : Link P a h s δ p w r d i,
    b.aligned (Y R) ∧ z.aligned (Y big) ∧ shell b - FiveBox.vol R / 8 * shell z ≤
      budgetAt γ R Λ (n-1-i)

  signed : vacuumSize (Y big n) * exp (-(slackLog E k)) ≤ ‖capTrace s (Y big n)‖

def LaterFourth (j : ℕ) (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d : ℕ) (ht : 0 < t) (J ρ : ℝ) (E : ℝ) (n : ℕ) (Λ : ℝ) :=
  ∃ Q Y, LaterRate j γ Q P a h s δ p w r d ht J ρ E n Y Λ ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*k)) ∧
    (Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*k))




theorem add_early {U : Serial.Bounds} {Λ : ℝ} (pay : Serial.Prefix P j U)
    (within : Serial.Within U t J ρ δ) (ph : 0 < h) (dd : 0 < d) (hd : 0 < δ)
    (sub : h ≤ ρ) (hk : 1 ≤ k) (γ : Grid D₀ θ k l.val) :
    ∀ᶠ n : ℕ in atTop, LaterFourth j γ P a h s δ p w r d ht J ρ E n Λ →
      Fourth γ P a h s δ p w r d ht J ρ E n Λ := by
  have pos : 0 < betaAt γ.scheme 0 := positive _ _
  filter_upwards [pay (a:=a) (s:=s) (p:=p) (w:=w) (r:=r) ht ph dd hd sub within hk pos]
    with n early
  rintro ⟨Q,Y,F,c,f,e⟩
  refine ⟨Q,Y,⟨F.shapes,F.depth,F.history,?_,F.step,F.signed⟩,c,f,e⟩
  intro R ok
  obtain ⟨I,rec₀⟩ := F.history R ok
  have track : Tracked P a h s δ p w r d j (Y R) := by
    intro i hi
    obtain ⟨b,_,u,_⟩ := F.step R ok i (hi.trans_le early.1)
    exact ⟨b,u⟩
  have through := early.2 le_rfl rec₀ track
  constructor
  · intro i hi
    by_cases in₀ : i ≤ j
    · obtain ⟨b,_,u,_⟩ := F.step R ok i hi
      exact ⟨b,u,fun _ => Serial.Priced.at_link (through i in₀).1 u⟩
    obtain ⟨b,u,v⟩ := F.rows R ok i (by omega) hi
    exact ⟨b,u,fun _ => v⟩
  · rcases le_or_gt n j with d₁|d₁
    · exact (through n d₁).2.last
    exact F.last R ok d₁

#print axioms add_early

end Shells

end YMCS.Level.PureGuard
