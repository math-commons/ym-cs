import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.ContinuousMap.Compact
import DepthLinear
set_option autoImplicit false
open Metric MeasureTheory Real Filter Set Topology
open scoped Classical
namespace YMCS.AnalyticHistory
noncomputable section
variable {X : Type} [TopologicalSpace X] [CompactSpace X] {R : ℝ}

lemma sample_mean {f : ℂ → C(X,ℂ)} {S : Set C(X,ℂ)} (v : Convex ℝ S) (p : 0 ≤ R)
    (c : ContinuousOn f (sphere 0 R)) (h : ∀ z ∈ sphere (0:ℂ) R, f z ∈ S) :
    circleAverage f 0 R ∈ closure S := by
  rw [circleAverage_eq_intervalAverage]
  have u : 0 < 2*π := by positivity
  have y : volume (uIoc 0 (2*π)) ≠ 0 := by
    rw [uIoc_of_le u.le,Real.volume_Ioc,sub_zero]
    exact (ENNReal.ofReal_pos.mpr u).ne'
  have q : volume (uIoc 0 (2*π)) ≠ ⊤ := by
    rw [uIoc_of_le u.le,Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top
  exact v.set_average_mem_closure y q
    (Eventually.of_forall fun θ => h _ (circleMap_mem_sphere 0 p θ))
    (intervalIntegrable_iff.mp (c.circleIntegrable p))

lemma far_one {z : ℂ} (hz : z ∈ sphere (0:ℂ) R) :
    R-1 ≤ ‖z-1‖ := by
  have a := norm_sub_norm_le z 1
  rwa [norm_one,show ‖z‖ = R from by simpa using hz] at a

lemma sample_identity {f : ℂ → ℂ} (p : 1 < R)
    (d : DiffContOnCl ℂ f (ball 0 R)) :
    circleAverage (fun z : ℂ => (z-1)⁻¹ * f z) 0 R = f 1 - f 0 := by
  have b : 0 < R := zero_lt_one.trans p
  have e (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) : z-1 ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr p).trans_le (far_one hz))
  have y : ContinuousOn f (sphere 0 R) :=
    d.2.mono (by rw [closure_ball _ b.ne']; exact sphere_subset_closedBall)
  have a : ContinuousOn (fun z : ℂ => ((z-0)/(z-1)) • f z) (sphere 0 R) :=
    ((continuousOn_id.sub (continuousOn_const (c := (0:ℂ)))).div (continuousOn_id.sub continuousOn_const) e).smul y
  have t : DiffContOnCl ℂ f (ball 0 |R|) := by rwa [abs_of_pos b]
  have s := t.circleAverage_smul_div (w := 1) (by simpa [abs_of_pos b] using p)
  have z := t.circleAverage
  refine Eq.trans ?_ (congrArg₂ (· - ·) s z)
  rw [← circleAverage_fun_sub (a.circleIntegrable b.le) (y.circleIntegrable b.le)]
  apply circleAverage_congr_sphere
  intro w hw
  rw [abs_of_pos b] at hw
  simp only [sub_zero,smul_eq_mul]
  have m := e _ hw
  field_simp
  ring

/-- Only the continuous totals have to vary continuously. The convex
set of permitted representations need not be closed, and its elements
need not come from any measurable choice of individual rows. -/
theorem circle_difference {f : ℂ → C(X,ℂ)} {S : Set C(X,ℂ)}
    (p : 1 < R) (v : Convex ℝ S)
    (c : ContinuousOn f (sphere 0 R))
    (d : ∀ x, DiffContOnCl ℂ (fun z => f z x) (ball 0 R))
    (h : ∀ z ∈ sphere (0:ℂ) R, (z-1)⁻¹ • f z ∈ S)
    {ε : ℝ} (he : 0 < ε) :
    ∃ y ∈ S, ∀ x, ‖f 1 x - f 0 x - y x‖ ≤ ε := by
  let g : ℂ → C(X,ℂ) := fun z => (z-1)⁻¹ • f z
  have b : 0 < R := zero_lt_one.trans p
  have e (z : ℂ) (hz : z ∈ sphere (0:ℂ) R) : z-1 ≠ 0 :=
    norm_pos_iff.mp ((sub_pos.mpr p).trans_le (far_one hz))
  have a : ContinuousOn g (sphere 0 R) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ e).smul c
  have eq : circleAverage g 0 R = f 1 - f 0 := by
    ext x
    let L : C(X,ℂ) →L[ℝ] ℂ := ContinuousMap.evalCLM ℝ x
    change L (circleAverage g 0 R) = _
    rw [← L.circleAverage_comp_comm (a.circleIntegrable b.le)]
    exact sample_identity p (d x)
  have r := sample_mean v b.le a h
  rw [eq] at r
  obtain ⟨y,q,s⟩ := Metric.mem_closure_iff.mp r ε he
  rw [dist_eq_norm] at s
  exact ⟨y,q,fun x => ((f 1 - f 0 - y).norm_coe_le_norm x).trans s.le⟩

end
end YMCS.AnalyticHistory
