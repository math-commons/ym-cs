import LevelShellsFourth
/-!
# Using only the central torus as a reference for all the other tori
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
structure Rate (γ : Grid D₀ θ k l.val) (Q : Shape3 → Prop)
    (P : Plan l 1) (a h s δ p w r : ℝ) (d : ℕ)
    (ht : 0 < t) (J ρ : ℝ) (E : ℝ)
    (n : ℕ) (Y : Shape3 → ℕ → Record) (Λ : ℝ) : Prop where
  shapes : Standard Q
  depth : 0 < n
  history : ∀ R, Q R → ∃ I, Recorded P a h s δ p w r d n (site γ.scheme R 0)
    (betaAt γ.scheme 0) k I (Y R)
  rows : ∀ R, Q R → Charts.ChartsAt P a h s δ p w r d n (Y R) ht J ρ k
  step : ∀ R, Q R → ∀ i, i < n → ∃ b z : Link P a h s δ p w r d i,
    b.aligned (Y R) ∧ z.aligned (Y big) ∧ shell b - FiveBox.vol R / 8 * shell z ≤
      budgetAt γ R Λ (n-1-i)

  signed : vacuumSize (Y big n) * exp (-(slackLog E k)) ≤ ‖capTrace s (Y big n)‖

def Fourth (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d : ℕ) (ht : 0 < t) (J ρ : ℝ) (E : ℝ) (n : ℕ) (Λ : ℝ) :=
  ∃ Q Y, Rate γ Q P a h s δ p w r d ht J ρ E n Y Λ ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*k)) ∧
    (Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*k))



theorem compare {Λ : ℝ} (hc : 0 ≤ Λ) (ph : 0 < h) (hd : 0 < δ)
    (f : Fourth γ P a h s δ p w r d ht J ρ E n Λ) :
    Shells.Check γ P a h s δ p w r d ht J ρ E n (geom l Λ) := by
  obtain ⟨Q,Y,F,ceiling,five,eight⟩ := f
  let m := fun i => rest l γ.scheme big δ n (Y big) i / 8
  refine ⟨Q,Y,m,⟨F.shapes,F.depth,F.history,F.rows,?_,F.signed⟩,ceiling,five,eight⟩
  intro R e i hi
  obtain ⟨b,z,u,v,x⟩ := F.step R e i hi
  refine ⟨b,z,u,v,?_⟩
  have q := F.shapes.center
  obtain ⟨I,rec₀⟩ := F.history big q
  have w := (cell rec₀ (F.rows _ q) F.shapes q hd ph hi z v).2
  have eq : m i = shell z / 8 := by unfold m; rw [w]
  have r₁ : FiveBox.vol big = 8 := by norm_num [FiveBox.vol,big]
  rw [deltaVol,r₁,eq]
  have g := x.trans (per_site γ Λ hc F.shapes e _)
  unfold chargeAt
  linarith

#print axioms compare

end Shells

end YMCS.Level.PureGuard
