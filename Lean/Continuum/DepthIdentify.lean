import DepthRecover
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
variable {G : Shape}
open VacuumDensity VacuumDensity.Mixed VacuumDensity.Mixed.Susceptibility YMCS.Variation
open YMCS.Variation.Depth YMCS.Stationary YMCS.Stationary.Reduced
variable {t : ℝ}

variable {r s : ℕ → Transition l τ M} {c : ℝ}

variable {β : ℝ} {V₀ : Field (fine l M) → ℝ}
    {u v : ℕ → Sample p M p.T} {z : Sample p M p.T}
    {a₁ : ∀ i, Complete (u i)} {a₂ : ∀ i, Complete (v i)}

/-- Identify the full trial germ with no common lower bound on the
real domains of the stationary centers. -/
lemma Complete.source_germ (gate : Gate p.t) (ht : 0 < τ) (a : Complete z)
    (d : ContDiffAt ℝ ω (off p.t a.step) 0) (f : ContDiffAt ℝ ω a.raw 0) :
    actualSource a =ᶠ[𝓝 0] a.raw := by
  refine join_germ (actual_reg a) f ?_
  filter_upwards [a.localEq,whiten_eq gate ht a.step d,
    read_pair_germ gate a.step (scaleHigh p.s₂),Propagation.boxes] with u e j h b
  obtain ⟨W,q⟩ := e
  have o := j W
  have m := h.self_of_nhds
  filter_upwards [q,h,Propagation.boxes] with x r y g
  have v : actualSource a (u,x) = Continuation.response a.G a.T.t u x := by
    rw [actualSource,Complete.exponent,source_read _ _ b g,response_eq b g]
  dsimp only at r
  rw [← o] at r
  rw [v,r]
  exact congrArg₂ (· * ·)
    (congrArg₂ (· / ·)
      (congrArg₂ (· * ·) (wave_read a m y k) (wave_read a m y 0))
      (wave_read a m y 0))
    (congrArg Complex.exp (congrArg₂ (· - ·) (phase_read a y) (phase_read a m)))

lemma Complete.grows (r : ∀ i, Complete (u i)) (h : Tendsto (fun i => (u i).n) atTop atTop) :
    Grows (fun i => (r i).step) :=
  h.congr (fun i => (r i).depth.symm)

theorem physical_jets (gate : Gate p.t) (ht : 0 < τ) (h : Converging l τ) : JetTest p := by
  intro M u v r s f _ c eq n m e
  have a := Complete.grows r n
  have b := Complete.grows s m
  have y : YMCS.Variation.Depth.Joint (fun i => (u i).F) (fun i => (v i).F) :=
    ⟨f,c,c.congr eq⟩
  have o := off_together gate ht h a b
  have w := raw_joint gate ht h a b y e
  exact ⟨source_jets (w.congr
    (fun i => ((r i).source_germ gate ht (o.fst i) (w.fst i)).symm)
    (fun i => ((s i).source_germ gate ht (o.snd i) (w.snd i)).symm)),det_jets gate ht h a b⟩

lemma Tracing.tested_jets (ht : 0 < τ) (x : Tracing p γ D P H₀) : JetTest p :=
  physical_jets x.gate ht x.limits

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
