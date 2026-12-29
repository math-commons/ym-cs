import ClosedContraction
import AngleRecovery
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}


variable {I J : Type} [Fintype I] [Fintype J]

lemma realRead_at (G : J → Series I) {v : I → ℝ} (h : ‖v‖ < 1) :
    ContDiffAt ℝ ω (realRead G) v :=
  contDiffAt_pi.mpr fun _ => Germ.real (analytic_eval _ h)

lemma gate_zero (M : Shape) (t : ℝ) : enter (M := M) t 0 = 0 := by
  funext i
  simp [enter,Conversion.physical,assemble]
  right
  change Angular.test ((t/2) • (0:Angular.R)) i.2 = 0
  rw [smul_zero,Angular.test_zero]; rfl

def expPoint (t : ℝ) (u : AngleSlot M → ℝ) : Field M := linksOf (atField (t/2) u)

structure Gate (t : ℝ) : Prop where
  pos : 0 < t
  inside : ∀ {M : Shape} {u : AngleSlot M → ℝ}, ‖u‖ ≤ 1 → ‖enter t u‖ ≤ ‖u‖
  regular : ∀ {M : Shape} {u : AngleSlot M → ℝ}, ‖u‖ < 1 → ContDiffAt ℝ ω (enter t) u
  reads : ∀ {M : Shape} {u : AngleSlot M → ℝ}, Propagation.Box u →
    Vacuum.lift (atField t (enter t u)) = expPoint t u

theorem gate_series {T : Fields M} (e : ConversionAt Angular.test (t/2) T)
    (u : AngleSlot M → ℝ) (hu : Propagation.Box u) :
    realRead (front T) u = enter t u := by
  funext i
  rw [realRead,eval_eq _ _ hu,front_real e,Complex.ofReal_re]

theorem admits_gate {j : ℝ} (d : Conversion.Disk t j) (h : j*t ≤ 1) : Gate t := by
  refine ⟨d.tiny,?_,?_,fun {N} {v} hv => d.lift N v hv⟩
  · intro N v hv
    obtain ⟨T,b,e⟩ := (d.errors N 0 le_rfl).1
    rw [← gate_series e v (unit_box hv)]
    have n := ImplicitRows.row_norm _ _ _ _ (front_bound le_rfl 1 b h)
    refine stays n (fun i => ?_) hv
    have z := unit_box (w := (0 : AngleSlot N → ℝ)) (by simp)
    rw [← read_zero _ z,front_real e,gate_zero,Pi.zero_apply,Complex.ofReal_zero]
  intro N v hv
  obtain ⟨T,b,e⟩ := (d.errors N 0 le_rfl).1
  refine (realRead_at (front T) hv).congr_of_eventuallyEq ?_
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hv)] with w hw
  exact (gate_series e w (unit_box hw.le)).symm

theorem gates : ∀ᶠ t in 𝓝[>] (0:ℝ), Gate t := by
  obtain ⟨j,_,b⟩ := Conversion.disks
  have f : Tendsto (fun t : ℝ => j*t) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id : Continuous (fun t : ℝ => j*t))
      |>.continuousWithinAt (x := 0) (s := Set.Ioi 0) |>.tendsto
  filter_upwards [b,f.eventually (gt_mem_nhds zero_lt_one)] with x e r
  exact admits_gate e r.le

end
end YMCS.Torus.Vacuum.Slice.Continuation
