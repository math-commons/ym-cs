import DepthTogether
import DepthJetTest
import RawFrameChange
import ActualForms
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

lemma frame_smooth (l : ℕ+) (M : Shape) :
    ContDiffAt ℝ ω (fun p : Space2 l M × Space2 l M => Moving.turn p.1 p.2) 0 := by
  let U := fun p : Space2 l M × Space2 l M => Slice.displace l M (rawPoint p.1) p.2.ofLp
  have h : FieldAt U 0 := field_displaced
    (fun e i j => (raw_regular (l := l) (M := M) 0 e i j).comp
      (f := @Prod.fst (Space2 l M) (Space2 l M)) 0 contDiffAt_fst) contDiffAt_snd
  have f : Front (U 0) := by
    change Front (Slice.displace l M (rawPoint 0) 0)
    rw [still,raw_zero,← lift_zero]
    exact front_lift 0
  simp_rw [Moving.turn_raw]
  exact (regular_restrict _).comp _ (coords h f)

def coarseAt (t : ℝ) (u : Vars M) := atField t (enter t u)
def highAt (t : ℝ) (s : Transition l τ M) (u : Vars M) := Slice.selected s.B (coarseAt t u)

lemma coarse_eq (t : ℝ) (u : Vars M) : coarseAt t u = Slice.assemble M (entryChart t u) := by
  rw [entryChart,map_smul]; rfl

lemma coarse_zero (t : ℝ) (M : Shape) : coarseAt t (0 : Vars M) = 0 := by
  rw [coarse_eq,chart_zero,map_zero]

lemma high_zero (t : ℝ) (s : Transition l τ M) : highAt t s 0 = 0 := by
  rw [highAt,coarse_zero,selected_zero]

lemma coarse_smooth (gate : Gate t) (M : Shape) : ContDiffAt ℝ ω (coarseAt (M := M) t) 0 := by
  simp_rw [funext (coarse_eq (M := M) t)]
  exact (Slice.assemble M).contDiff.contDiffAt.comp _ (chart_smooth gate M)

lemma coarse_small (gate : Gate t) (M : Shape) :
    Tendsto (coarseAt (M := M) t) (𝓝 0) (𝓝 0) := by
  simpa only [coarse_zero] using (coarse_smooth gate M).continuousAt.tendsto

lemma high_together (gate : Gate t) (ht : 0 < τ) (h : ∀ n, PathLimit l τ n)
    (a : Grows r) (b : Grows s) :
    YMCS.Variation.Depth.Together (fun i => highAt t (r i)) (fun i => highAt t (s i)) := by
  have w : YMCS.Variation.Depth.Together (fun i => (r i).path) (fun i => (s i).path) := by
    refine ⟨fun i => ((r i).critical ht).smooth,fun i => ((s i).critical ht).smooth,?_⟩
    intro n j _ v
    obtain ⟨y,k⟩ := h j M
    have u : YMCS.Variation.Depth.Joint (fun i => dAt j (r i).path)
        (fun i => dAt j (s i).path) := ⟨y,k r a,k s b⟩
    exact u.eval (YMCS.Variation.Depth.Joint.const v)
  have p := (w.comp (YMCS.Variation.Depth.Together.same (chart_smooth gate M)) (fun _ => chart_zero _ _)
    (fun _ => chart_zero _ _)).post contDiff_snd
  refine p.congr ?_ ?_
  · intro i
    exact Eventually.of_forall fun u => by rw [highAt,coarse_eq]; rfl
  · intro i
    exact Eventually.of_forall fun u => by rw [highAt,coarse_eq]; rfl

def moved (t : ℝ) (s : Transition l τ M) (u : Vars M × Space2 l M) :=
  Moving.turn (highAt t s u.1) u.2

def off (t : ℝ) (s : Transition l τ M) (u : Vars M × Space2 l M) :=
  s.joint (coarseAt t u.1,moved t s u)

lemma moved_zero (t : ℝ) (s : Transition l τ M) : moved t s 0 = 0 := by
  change Moving.turn (highAt t s 0) 0 = 0
  rw [turn_origin,high_zero]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
