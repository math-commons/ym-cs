import DepthOff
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

def Converging (l : ℕ+) (τ : ℝ) := ∀ n, FormLimit l τ n ∧ PathLimit l τ n

lemma energy_together (ht : 0 < τ) (h : Converging l τ)
    (a : Grows r) (b : Grows s) :
    YMCS.Variation.Depth.Together (fun i => (r i).joint) (fun i => (s i).joint) := by
  refine ⟨fun i => ((r i).critical ht).regular,fun i => ((s i).critical ht).regular,?_⟩
  intro n
  apply joint_below (x := r) (y := s)
  intro j _ v
  obtain ⟨T,q⟩ := (h j).1 (fine l M)
  exact ⟨T v,form_eval (q _ a) tendsto_const_nhds,form_eval (q _ b) tendsto_const_nhds⟩

set_option maxHeartbeats 550000 in
lemma moved_together (gate : Gate t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows r) (b : Grows s) :
    YMCS.Variation.Depth.Together (fun i => moved t (r i)) (fun i => moved t (s i)) := by
  have q := high_together gate ht (fun n => (h n).2) a b
  have j := q.comp (YMCS.Variation.Depth.Together.same (contDiffAt_fst (p := (0 : Vars M × Space2 l M))))
    (fun _ => rfl) (fun _ => rfl)
  have g := j.prod (YMCS.Variation.Depth.Together.same contDiffAt_snd)
  have o (w : ℕ → Transition l τ M) : YMCS.Variation.Depth.Origin
      (fun i (p : Vars M × Space2 l M) => (highAt t (w i) p.1,p.2)) := by
    intro i
    change (highAt t (w i) 0, (0 : Space2 l M)) = 0
    rw [high_zero]; rfl
  have d := (YMCS.Variation.Depth.Together.same (frame_smooth l M)).comp g (o r) (o s)
  exact d

lemma off_together (gate : Gate t) (ht : 0 < τ) (h : Converging l τ)
    (a : Grows r) (b : Grows s) :
    YMCS.Variation.Depth.Together (fun i => off t (r i)) (fun i => off t (s i)) := by
  have q := moved_together gate ht h a b
  have f : ContDiffAt ℝ ω (fun w : Vars M × Space2 l M => coarseAt t w.1) 0 :=
    ContDiffAt.comp (f := @Prod.fst (Vars M) (Space2 l M)) (g := coarseAt t)
      0 (coarse_smooth gate M) contDiffAt_fst
  exact (energy_together ht h a b).comp ((YMCS.Variation.Depth.Together.same f).prod q)
    (fun i => Prod.ext (coarse_zero t M) (moved_zero t (r i)))
    (fun i => Prod.ext (coarse_zero t M) (moved_zero t (s i)))

lemma left_germ (gate : Gate t) (s : Transition l τ M) :
    ∀ᶠ u : Vars M in 𝓝 0, leftAction s.B (coarseAt t u) =ᶠ[𝓝 0]
      (fun v => off t s (u,v)) := by
  have hb := (Schur.history (tower_properties (data (Inputs.solved s.old.live)).2.1).1).1
  exact (coarse_small gate M).eventually (Moving.chart s.B hb)

lemma second_germ (gate : Gate t) (s : Transition l τ M) :
    ∀ᶠ u : Vars M in 𝓝 0, D₂ (leftAction s.B (coarseAt t u)) 0 =
      D₂ (fun v => off t s (u,v)) 0 := by
  filter_upwards [left_germ gate s] with u h using (same₂ h).self_of_nhds

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
