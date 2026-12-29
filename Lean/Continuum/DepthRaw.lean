import DepthWave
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

def Complete.aux (a : Complete z) (j : ℤ) := waveFactor p.t (scaleHigh p.s₂) a.T.t a.step j

def Complete.oldPhase (a : Complete z) (w : Args l M) :=
  readTotal z.x (phaseAt p.t (scaleHigh p.s₂) a.step w)

def Complete.raw (a : Complete z) (w : Args l M) :=
  a.aux k w * a.aux 0 w / a.aux 0 w *
    Complex.exp (a.oldPhase w - a.oldPhase (stillAt w))

lemma Complete.temp_eq (a : Complete z) : ((a.T.t^2:ℝ):ℂ)⁻¹ = (z.F:ℂ) := by
  rw [a.temp,inv_pow,Real.sq_sqrt z.pos.le,Complex.ofReal_inv,inv_inv]

lemma aux_together (gate : Gate p.t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows (fun i => (a₁ i).step)) (b : Grows (fun i => (a₂ i).step))
    (c : YMCS.Variation.Depth.Joint (fun i => (u i).F) (fun i => (v i).F)) (j : ℤ) :
    YMCS.Variation.Depth.Together (fun i => (a₁ i).aux j) (fun i => (a₂ i).aux j) := by
  have y := (c.map Complex.continuous_ofReal).congr
    (fun i => (a₁ i).temp_eq.symm) (fun i => (a₂ i).temp_eq.symm)
  have e := wave_energy_joint gate ht (off_together gate ht h a b) (scaleHigh p.s₂)
  have f := ((YMCS.Variation.Depth.Together.constant y).times e).post (f := Complex.exp) contDiff_id.cexp
  exact f.times (wave_weight_joint gate ht h a b _ j)

lemma old_together (gate : Gate p.t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows (fun i => (a₁ i).step)) (b : Grows (fun i => (a₂ i).step))
    (c : sharedInputs u v) :
    YMCS.Variation.Depth.Together (fun i => (a₁ i).oldPhase) (fun i => (a₂ i).oldPhase) := by
  have e := phase_together gate ht h a b (scaleHigh p.s₂)
  have g : YMCS.Variation.Depth.Together (fun i => readTotal (u i).x) (fun i => readTotal (v i).x) :=
    ⟨fun _ => read_smooth _,fun _ => read_smooth _,c⟩
  exact g.comp e (fun _ => phase_zero _ _ _) (fun _ => phase_zero _ _ _)

lemma raw_joint (gate : Gate p.t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows (fun i => (a₁ i).step)) (b : Grows (fun i => (a₂ i).step))
    (c : YMCS.Variation.Depth.Joint (fun i => (u i).F) (fun i => (v i).F))
    (g : sharedInputs u v) :
    YMCS.Variation.Depth.Together (fun i => (a₁ i).raw) (fun i => (a₂ i).raw) := by
  have e := aux_together gate ht h a b c k
  have y := aux_together gate ht h a b c 0
  have d := y.inverse one_ne_zero (fun _ => wave_at_zero _ _ _ _ _) (fun _ => wave_at_zero _ _ _ _ _)
  have m := old_together gate ht h a b g
  have t : ContDiffAt ℝ ω (stillAt (l := l) (M := M)) 0 := contDiffAt_fst.prodMk contDiffAt_const
  have q := (m.difference (m.pre t rfl)).post (f := Complex.exp) contDiff_id.cexp
  unfold Complete.raw
  simp only [div_eq_mul_inv]
  exact ((e.times y).times d).times q

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
