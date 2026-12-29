import TwinEligible
/-!
# Physical reading with a choice of peak or integrated bounds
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

open Joint SiteCut.Paired

def Replacement (l : ℕ+) (γ : Grid D₀ θ k l.val) (R : Shape3) (σ : ℝ) (n : ℕ) :=
  let m := Probe.Replica.degree (betaAt γ.scheme 0)
  let S := speed γ σ
  let β := betaAt γ.scheme 0
  let M := site γ.scheme R 0
  Signal.Increment m S l k n β M ∨ Signal.Budget m S l k n β M

def ReplacementLate (j : ℕ) (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d : ℕ) (ht : 0 < t) (J ρ σ : ℝ) (n : ℕ) :=
  ∃ Q Y, LaterData j γ Q P a h s δ p w r d ht J ρ n Y ∧ (∀ R, Q R → Replacement l γ R σ n) ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2*deficit (readings s n Y) ≤ WindowTest.limit (2*k)) ∧
    (Q = Eight → 2*eightCost (readings s n Y) ≤ WindowTest.limit (2*k))



theorem replacement_late (mesh : ∀ R, faces R ≤ 648 → Probe.Replica.Priced γ R σ)
    (h₁ : ReplacementLate j γ P a h s δ p w r d ht J ρ σ n) :
    ReplicaLate j γ P a h s δ p w r d ht J ρ σ n := by
  obtain ⟨Q,Y,f,test,rest⟩ := h₁
  refine ⟨Q,Y,f,fun R v => ?_,rest⟩
  have u := mesh R (f.shapes.size v)
  obtain ⟨b,hb,pr⟩ := u.fee
  have w : 0 ≤ betaAt γ.scheme 0 := (positive _ _).le
  rcases test R v with h|h
  · exact Signal.of_peak u.even w (by linarith only [u.large]) (Signal.increment u.large hb pr h)
  exact Signal.of_budget u.even h

#print axioms replacement_late

end Charts

end YMCS.Level.PureGuard
