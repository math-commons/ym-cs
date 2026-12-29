import HaarRecover
/-!
# The return comparison needs no assumed vacuum pressure bounds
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
structure EndData (γ : Grid D₀ θ k l.val) (Q : Shape3 → Prop)
    (P : Plan l 1) (a h s δ p w r : ℝ) (d : ℕ)
    (ht : 0 < t) (J ρ : ℝ) (n : ℕ) (Y : Shape3 → ℕ → Record) : Prop where
  shapes : Standard Q
  depth : 0 < n
  history : ∀ R, Q R → ∃ I, Recorded P a h s δ p w r d n (site γ.scheme R 0)
    (betaAt γ.scheme 0) k I (Y R)
  rows : ∀ R, Q R → ChartsAt P a h s δ p w r d n (Y R) ht J ρ k

def EndPrice (Q : Shape3 → Prop) (s σ : ℝ) (γ : Grid D₀ θ k l.val)
    (n : ℕ) (Y : Shape3 → ℕ → Record) :=
  HaarCost.Balance Q s (speed γ σ) n Y ∨ ∀ R, Q R → PriceAt s σ (Y R n)

def EndTest (γ : Grid D₀ θ k l.val) (P : Plan l 1) (a h s δ p w r : ℝ)
    (d : ℕ) (ht : 0 < t) (J ρ σ : ℝ) (n : ℕ) :=
  ∃ Q Y, EndData γ Q P a h s δ p w r d ht J ρ n Y ∧ EndPrice Q s σ γ n Y ∧
    exp (FiveBox.offset (readings s n Y)) ≤ 3/4*((2*k:ℕ):ℝ) ∧
    (Q = FiveBox.Boxes → 2048*deficit (readings s n Y) ≤ tolerance (2*k)) ∧
    (Q = Eight → 2048*eightCost (readings s n Y) ≤ tolerance (2*k))

theorem before_terminal (src : Setup γ P a h s δ p w r u₀ d m L₀ z t J ρ η ξ σ p₀ D₁ τ E)
    (cap : Cover γ P ht J ρ h h₁ s δ ε K)
    (cfg : AngularTest.Setup γ P a h s δ p w r u₀ d m m₁ t J ρ ρ₀ w₁ q₁ τ D₁ p₀)
    (first : ModeTest.First ht J ρ h) (he : Source.Budget ε)
    (g₀ : 0 ≤ K) (g₁ : 0 ≤ K₁) (paid : 4*max K K₁ ≤ τ*ε) (hd : 0 < δ)
    (seed : Seed.At P h₁ δ ε K₁ k (betaAt γ.scheme n))
    (data : EndData γ Q P a h s δ p w r d ht J ρ n Y)
    (init : Initial p₀ γ u₀ n) (R : Shape3) (ok : Q R) :
    BeforePrice γ R s h σ d n (Y R) := by
  obtain ⟨I,f⟩ := data.history R ok
  have sz := data.shapes.size ok
  have rows := (data.rows R ok).real
  have out := (rows.anchors src.moves src.wide f).outputs src.cuts src.rates src.safe src.funds.height f
  have links (i) (hi : i < n) : Links p₀ (outer u₀) (Y R i) := by
    by_cases h₀ : i = 0
    · rw [h₀,f.1]
      exact init R sz
    exact input_links rows src.cuts src.nest src.rates src.safe src.ready src.funds.height
      src.out sz f (Nat.pos_of_ne_zero h₀) hi.le
  have ph : Selected P a h s δ p w r σ d n (Y R) := by
    intro i hi
    obtain ⟨b₁,eq,free⟩ := Charts.protect cap (data.rows R ok) f seed he g₀ g₁ src.slope paid hd i hi
    have lifted := lifted cap b₁ cfg first (data.rows R ok).phase f hi eq free
    exact ⟨b₁,eq,b₁.funded lifted src.ratio src.slope src.room src.cuts src.nest
      src.funds src.out src.input f sz links hi eq⟩
  have e := Chosen.compare src.cuts src.bill src.rates.base src.ready src.funds src.out sz f out ph
  exact e.1

#print axioms before_terminal

end Charts

end YMCS.Level.PureGuard
