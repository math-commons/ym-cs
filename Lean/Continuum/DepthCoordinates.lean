import DepthPhysical
import DepthCompact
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

def leave (t : ℝ) (u : Vars M) : Vars M :=
  fun i => 2 * (Angular.undo (Slice.assemble M u i.1) i.2 / t)

lemma leave_zero (M : Shape) (t : ℝ) : leave (M := M) t 0 = 0 := by
  funext i
  simp [leave,Angular.undo_zero]

lemma leave_reg (M : Shape) (t : ℝ) : ContDiffAt ℝ ω (leave (M := M) t) 0 := by
  apply contDiffAt_pi.mpr
  intro i
  have e : ContDiffAt ℝ ω (fun u : Vars M => Slice.assemble M u i.1) 0 :=
    contDiffAt_pi.mp (Slice.assemble M).contDiff.contDiffAt _
  have h : ContDiffAt ℝ ω Angular.undo (Slice.assemble M 0 i.1) := by
    rw [map_zero]; exact outgoing.1
  exact contDiffAt_const.mul ((contDiffAt_pi.mp (h.comp 0 e) i.2).div_const _)

lemma leave_germ (M : Shape) (v : 0 < t) :
    ∀ᶠ u : Vars M in 𝓝 0,
      Link.angular (t/2) (Vacuum.lift (Slice.assemble M u)) = leave t u := by
  have m : ∀ᶠ u : Vars M in 𝓝 0, ∀ i : Site M × Axis,
      Angular.undo (Slice.assemble M u i) = Link.rad (Conversion.length (Slice.assemble M u i)) • Slice.assemble M u i := by
    refine eventually_all.mpr fun i => ?_
    have a : Tendsto (fun u : Vars M => Slice.assemble M u i) (𝓝 0) (𝓝 0) := by
      simpa [Function.comp_def] using ((continuous_apply i).comp (Slice.assemble M).continuous).tendsto 0
    exact a.eventually local_rad
  filter_upwards [m] with u hu
  let z := t⁻¹ • u
  have q : t • Slice.assemble M z = Slice.assemble M u := by
    rw [← map_smul,smul_inv_smul₀ v.ne']
  have f (i) : t • Slice.assemble M z i = Slice.assemble M u i := congrFun q i
  funext i
  rw [← show atField t z = Slice.assemble M u from q,out_angle v,Link.angles,← Conversion.size_at v,f,
    leave,hu,Pi.smul_apply,smul_eq_mul]
  change 2 * (_ * (t⁻¹ * u i)) = 2 * (_ * u i / t)
  ring

def entryChart (t : ℝ) (u : Vars M) : Vars M := t • enter t u

lemma chart_zero (M : Shape) (t : ℝ) : entryChart (M := M) t 0 = 0 := by
  rw [entryChart,gate_zero,smul_zero]

lemma chart_smooth (gate : Gate t) (M : Shape) :
    ContDiffAt ℝ ω (entryChart (M := M) t) 0 :=
  (contDiffAt_const (c := t)).smul (gate.regular (M := M) (u := 0) (by simp))

def rawAngles (t : ℝ) (s : Transition l τ M) : Vars M → Vars (fine l M) :=
  (leave t ∘ fineInput l M) ∘ s.path ∘ entryChart t

lemma rawAngles_zero (t : ℝ) (s : Transition l τ M) : rawAngles t s 0 = 0 := by
  simp only [rawAngles,Function.comp_apply,chart_zero,Transition.path,station_zero,map_zero,leave_zero]

lemma rawAngles_germ (s : Transition l τ M) (gate : Gate t) :
    ∀ᶠ u : Vars M in 𝓝 0, Link.angular (t/2)
      (s.B.center (Vacuum.lift (atField t (enter t u)))) = rawAngles t s u := by
  have b : Tendsto (entryChart (M := M) t) (𝓝 0) (𝓝 0) := by
    simpa only [chart_zero] using (chart_smooth gate M).continuousAt.tendsto
  have v : Tendsto (fun u => fineInput l M (s.path (entryChart t u))) (𝓝 0) (𝓝 0) :=
    (by simpa only [map_zero] using (fineInput l M).continuous.tendsto 0 :
      Tendsto (fineInput l M) (𝓝 0) (𝓝 0)).comp ((station_tends s.B).comp b)
  have e : Tendsto (fun u => atField t (enter t u)) (𝓝 (0 : Vars M)) (𝓝 0) :=
    (small_field t).comp (by simpa only [gate_zero] using
      (gate.regular (M := M) (u := 0) (by simp)).continuousAt.tendsto)
  filter_upwards [e.eventually (selected_point s.B),v.eventually (leave_germ _ gate.pos)] with u g h
  rw [← g,show atField t (enter t u) = Slice.assemble M (entryChart t u) by
    rw [entryChart,map_smul]; rfl]
  exact h

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
