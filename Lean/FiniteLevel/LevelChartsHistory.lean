import LevelRepeatThermal
/-!
# Real corrections and phase rows on the selected links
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
def Row (b : Link P a h s δ p w r d i) (ht : 0 < t) (J ρ : ℝ) (k : ℕ) :=
  LocalCorrection ht J ρ h b.β k b.I (candidate i P.t b.β b.A b.G) ∧
    SignedInput.Rows b.I ht J ρ h k

def Last (P : Plan l 1) (ht : 0 < t) (J ρ h : ℝ) (k n : ℕ) (x : Record) :=
  ∃ (C : Schur.Cov x.shape) (A : Field x.shape → ℝ) (G : Dens x.shape),
    P.Has n x.shape x.coupling C A G ∧
    LocalCorrection ht J ρ h x.coupling k x.law (candidate n P.t x.coupling A G)

structure ChartsAt (P : Plan l 1) (a h s δ p w r : ℝ) (d n : ℕ) (X : ℕ → Record)
    (ht : 0 < t) (J ρ : ℝ) (k : ℕ) : Prop where
  links : ∀ i, i < n → ∃ b : Link P a h s δ p w r d i,
    b.aligned X ∧ (0 < i → Row b ht J ρ k)
  last : Last P ht J ρ h k n (X n)

variable (v₀ : ChartsAt P a h s δ p w r d n X ht J ρ k)
include v₀
theorem ChartsAt.real : Corrections P ht J ρ h k n X := by
  intro i hi stop
  rcases stop.eq_or_lt with e|e
  · subst i; exact v₀.last
  obtain ⟨b,⟨x,_⟩,f⟩ := v₀.links _ e
  rw [x]
  exact ⟨b.C,b.A,b.G,b.prev,(f hi).1⟩

theorem ChartsAt.phase : ModeTest.Later ht J ρ h k n X := by
  intro i hi stop
  obtain ⟨b,⟨x,_⟩,f⟩ := v₀.links _ stop
  rw [x]
  exact (f hi).2

#print axioms ChartsAt.real
#print axioms ChartsAt.phase

end Charts

end YMCS.Level.PureGuard
