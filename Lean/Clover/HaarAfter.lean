import HaarEndTest
/-!
# The terminal test only asks for chart work past a fixed segment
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
structure LaterData (j : ℕ) (γ : Grid D₀ θ k l.val) (Q : Shape3 → Prop)
    (P : Plan l 1) (a h s δ p w r : ℝ) (d : ℕ)
    (ht : 0 < t) (J ρ : ℝ) (n : ℕ) (Y : Shape3 → ℕ → Record) : Prop where
  shapes : Standard Q
  depth : 0 < n
  history : ∀ R, Q R → ∃ I, Recorded P a h s δ p w r d n (site γ.scheme R 0)
    (betaAt γ.scheme 0) k I (Y R)
  kept : ∀ R, Q R → Tracked P a h s δ p w r d (j+1) (Y R)
  later : ∀ R, Q R → ∀ i, j < i → i < n → ∃ b : Link P a h s δ p w r d i,
    b.aligned (Y R) ∧ Row b ht J ρ k
  last : ∀ R, Q R → Last P ht J ρ h k n (Y R n)

def LateTest (j : ℕ) (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d : ℕ) (ht : 0 < t) (J ρ σ : ℝ) (n : ℕ) :=
  ∃ Q Y, LaterData j γ Q P a h s δ p w r d ht J ρ n Y ∧ EndPrice Q s σ γ n Y ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*k)) ∧
    (Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*k))


theorem terminal_prefix {U : Serial.Bounds} (pay : Serial.Prefix P j U)
    (within : Serial.Within U t J ρ δ) (ph : 0 < h) (dd : 0 < d) (hd : 0 < δ)
    (sub : h ≤ ρ) (hk : 1 ≤ k) (γ : Grid D₀ θ k l.val) :
    ∀ᶠ n : ℕ in atTop, LateTest j γ P a h s δ p w r d ht J ρ σ n →
      EndTest γ P a h s δ p w r d ht J ρ σ n := by
  have pos : 0 < betaAt γ.scheme 0 := positive _ _
  filter_upwards [pay (a:=a) (s:=s) (p:=p) (w:=w) (r:=r) ht ph dd hd sub within hk pos]
    with n early
  rintro ⟨Q,Y,F,rest⟩
  refine ⟨Q,Y,⟨F.shapes,F.depth,F.history,?_⟩,rest⟩
  intro R ok
  obtain ⟨I,rec₀⟩ := F.history R ok
  have through := early.2 le_rfl rec₀ (fun i hi => F.kept R ok i (by omega))
  refine ⟨?_,F.last R ok⟩
  intro i hi
  by_cases in₀ : i ≤ j
  · obtain ⟨b,u⟩ := F.kept R ok i (by omega)
    exact ⟨b,u,fun _ => Serial.Priced.at_link (through i in₀).1 u⟩
  obtain ⟨b,u,v⟩ := F.later R ok i (by omega) hi
  exact ⟨b,u,fun _ => v⟩

#print axioms terminal_prefix

end Charts

end YMCS.Level.PureGuard
