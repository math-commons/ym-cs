import LevelGroupSeries
/-!
# Analyticity of the full series on the open complex polydisk
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
variable (h : Summable (fun a => ‖c a‖))
include h

set_option maxHeartbeats 700000 in
lemma power : HasFPowerSeriesOnBall (read T c) (expansion T c) 0 1 := by
  refine ⟨?_,one_pos,?_⟩
  · have e := (expansion T c).le_radius_of_summable_norm (r := 1)
      (by simpa using converges T c h)
    simpa using e
  intro z hz
  simp only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one] at hz
  have a := (summable T c hz.le h).hasSum.tsum_fiberwise T.d
  rw [zero_add]
  refine a.congr_fun ?_
  intro n
  have t := (ContinuousMultilinearMap.apply ℂ (fun _ : Fin n => Vec ι) ℂ
    (fun _ => z)).hasSum (multi_sum T c h n).hasSum
  exact (t.congr_fun (g := fun i : fiber T n => term T c z i.val)
    (fun i => (diagonal T c i.val i.property z).symm)).tsum_eq.symm

theorem regular {Y : Vec ι} (a : ‖Y‖ < 1) : AnalyticAt ℂ (read T c) Y := by
  apply (power T c h).analyticOnNhd Y
  simpa only [Metric.mem_eball,edist_dist,dist_zero_right,ENNReal.ofReal_lt_one]

#print axioms regular

end Group

end YMCS.Level.PureGuard
