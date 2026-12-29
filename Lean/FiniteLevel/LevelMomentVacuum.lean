import LevelMomentPhases
import LevelCenterInput
/-!
# The link upper bound alone supplies the terminal vacuum ceiling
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

theorem Links.vacuum (link : Links p₀ s x) (hs : 0 < s) (hb : 0 ≤ x.coupling) :
    capMass s x ≤ vacuumSize x * exp (p₀.C * Forest.count x.shape) := by
  let cost := vacuumSize x * exp (p₀.C * Forest.count x.shape)
  have nn : 0 ≤ cost := by unfold cost vacuumSize; positivity
  have u (V : Field x.shape) : ‖(capLaw s x.law).a V‖ ≤ cost := by
    have eq : ‖(capLaw s x.law).a V‖ = cappedWeight s x.law V := by
      change ‖(Noise.region x.shape s).indicator x.law.a V‖ = _
      by_cases e : V ∈ Noise.region x.shape s <;> simp [cappedWeight,e]
    rw [eq]
    by_cases ne : cappedWeight s x.law V = 0
    · rwa [ne]
    have p₁ := link.upper V ne
    rw [show cappedWeight s x.law 1 = vacuumSize x by
      exact Set.indicator_of_mem (vacuum_in x.shape hs.le) _] at p₁
    refine p₁.trans (mul_le_of_le_one_right nn ?_)
    rw [Torus.gauge,Real.exp_le_one_iff]
    have hp := p₀.coupling
    nlinarith only [mul_nonneg (mul_nonneg
      (show 0 ≤ p₀.κ+2*p₀.c^2 by positivity) hb) (energy_nonneg V)]
  have k₀ := integral_mono (capLaw s x.law).ia.norm (integrable_const cost) u
  simpa [capMass,Laws.mass,Measure.real,cost] using k₀

#print axioms Links.vacuum

end YMCS.Level.PureGuard
