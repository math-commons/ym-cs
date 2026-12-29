import LevelExtractVanish
/-!
# The finite-size accuracy needed only on the high integral and Hessian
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
namespace Extract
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
structure Test (γ : Grid D₀ θ k l.val) (Q : Shape3 → Prop)
    (P : Plan l 1) (a h s δ p w r : ℝ) (d : ℕ)
    (ht : 0 < t) (J ρ : ℝ) (E : ℝ)
    (n : ℕ) (Y : Shape3 → ℕ → Record) (m c : ℕ → ℝ) : Prop where
  shapes : Standard Q
  depth : 0 < n
  history : ∀ R, Q R → ∃ I, Recorded P a h s δ p w r d n (site γ.scheme R 0)
    (betaAt γ.scheme 0) k I (Y R)
  rows : ∀ R, Q R → Charts.ChartsAt P a h s δ p w r d n (Y R) ht J ρ k
  step : ∀ R, Q R → ∀ i, i < n → ∃ b z : Link P a h s δ p w r d i,
    b.aligned (Y R) ∧ z.aligned (Y big) ∧ shell b - shell z - m i * deltaVol R ≤ c i
  small : ∑ i ∈ Finset.range n, c i ≤ slackLog E k / 4
  signed : vacuumSize (Y big n) * exp (-(slackLog E k)) ≤ ‖capTrace s (Y big n)‖

variable {m₀ c₀ : ℕ → ℝ}

theorem Test.bill (f : Test γ Q P a h s δ p w r d ht J ρ E n Y m₀ c₀)
    (ph : 0 < h) (hd : 0 < δ) (e : Q R) :
    (∑ i ∈ Finset.range n, rest l γ.scheme R δ n (Y R) i) -
    (∑ i ∈ Finset.range n, rest l γ.scheme big δ n (Y big) i) -
    (∑ i ∈ Finset.range n, m₀ i) * deltaVol R ≤ slackLog E k / 4 := by
  obtain ⟨I,y⟩ := f.history R e
  have big₀ := f.shapes.center
  obtain ⟨T,v⟩ := f.history big big₀
  rw [sum_mul,← sum_sub_distrib,← sum_sub_distrib]
  refine le_trans (sum_le_sum ?_) f.small
  intro i hi
  have u := mem_range.mp hi
  obtain ⟨b,z,j,j₁,c⟩ := f.step _ e i u
  rw [(cell y (f.rows _ e) f.shapes e hd ph u b j).2,
    (cell v (f.rows _ big₀) f.shapes big₀ hd ph u z j₁).2]
  exact c

#print axioms Test.bill

end Extract

end YMCS.Level.PureGuard
