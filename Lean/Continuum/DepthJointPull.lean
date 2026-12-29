import DepthTransport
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

lemma raw_reg (gate : Gate t) (ht : 0 < τ) (s : Transition l τ M) :
    ContDiffAt ℝ ω (rawAngles t s) 0 := by
  have h : ContDiffAt ℝ ω (leave t ∘ fineInput l M) 0 :=
    ContDiffAt.comp _ (by rw [map_zero]; exact leave_reg _ _) (fineInput l M).contDiff.contDiffAt
  have e := (s.critical ht).smooth
  have f := ContDiffAt.comp (f := entryChart t) (g := s.path) 0
    (by rw [chart_zero]; exact e) (chart_smooth gate M)
  exact ContDiffAt.comp 0 (f := s.path ∘ entryChart t) (g := leave t ∘ fineInput l M)
    (by simp only [Function.comp_apply,chart_zero,Transition.path,station_zero]; exact h) f

lemma raw_below (gate : Gate t) (ht : 0 < τ) (h : ∀ n, PathLimit l τ n)
    (a : Grows r) (b : Grows s) (n : ℕ) :
    Below n (fun i => rawAngles t (r i)) (fun i => rawAngles t (s i)) := by
  have w : Below n (fun i => (r i).path) (fun i => (s i).path) := by
    intro j _ v
    obtain ⟨y,k⟩ := h j M
    have u : YMCS.Variation.Depth.Joint (fun i => dAt j (r i).path)
        (fun i => dAt j (s i).path) := ⟨y,k r a,k s b⟩
    exact u.eval (YMCS.Variation.Depth.Joint.const v)
  have e : SmoothAtZero (fun _ : ℕ => entryChart (M := M) t) := fun _ => chart_smooth gate M
  have z : YMCS.Variation.Depth.Origin (fun _ : ℕ => entryChart (M := M) t) := fun _ => chart_zero _ _
  have g : SmoothAtZero (fun i => (r i).path) := fun i => ((r i).critical ht).smooth
  have g' : SmoothAtZero (fun i => (s i).path) := fun i => ((s i).critical ht).smooth
  have k := Below.comp g e g' e z z w (fun _ _ _ => YMCS.Variation.Depth.Joint.const _)
  have f : SmoothAtZero (fun _ : ℕ => leave t ∘ fineInput l M) := fun _ =>
    ContDiffAt.comp _ (by rw [map_zero]; exact leave_reg _ _) (fineInput l M).contDiff.contDiffAt
  refine Below.comp f (smooth_comp g e z) f (smooth_comp g' e z) ?_ ?_
    (fun _ _ _ => YMCS.Variation.Depth.Joint.const _) k
  · intro i; simp only [Function.comp_apply,chart_zero,Transition.path,station_zero]
  · intro i; simp only [Function.comp_apply,chart_zero,Transition.path,station_zero]

variable {A B : ℕ → YMCS.AnalyticHistory.Family (fine l M)}
    {U U' : ℕ → YMCS.AnalyticHistory.Family M}

lemma run_joint (gate : Gate t) (ht : 0 < τ) (h : ∀ n, PathLimit l τ n)
    (a : Grows r) (b : Grows s)
    (e : ∀ i, readTotal (U i) =ᶠ[𝓝 0] readTotal (A i) ∘ rawAngles t (r i))
    (f : ∀ i, readTotal (U' i) =ᶠ[𝓝 0] readTotal (B i) ∘ rawAngles t (s i))
    (w : ∀ n, Below n (fun i => readTotal (A i)) (fun i => readTotal (B i))) (n : ℕ) :
    Below n (fun i => readTotal (U i)) (fun i => readTotal (U' i)) := by
  have k := Below.comp (fun i => read_smooth (A i)) (fun i => raw_reg gate ht (r i))
    (fun i => read_smooth (B i)) (fun i => raw_reg gate ht (s i))
    (fun i => rawAngles_zero _ _) (fun i => rawAngles_zero _ _)
    (w n) (raw_below gate ht h a b n)
  intro j hj v
  exact (k j hj v).congr (fun i => DFunLike.congr_fun (d_agree (e i) j).symm v)
    (fun i => DFunLike.congr_fun (d_agree (f i) j).symm v)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
