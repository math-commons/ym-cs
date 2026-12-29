import TorusStressWide
/-! Choose the five-box tolerances from the target rank. Retain an additive one eighth of slack below the earlier upper diagnostic. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Real Five.Exterior Five.Exterior.LimitRank Shell.LocalPhase
variable {S : Spectrum D} {r d : ℕ} {C B T R H δ ε K s : ℝ}

def rankCost (r : ℕ) := log ((r:ℝ)+1/8)

lemma rankCost_nonneg (h : 0 < r) : 0 ≤ rankCost r :=
  log_nonneg (by linarith [show (1:ℝ) ≤ r by exact_mod_cast h])

lemma rankCost_exp (r : ℕ) : exp (rankCost r) = (r:ℝ)+1/8 :=
  exp_log (by positivity)

lemma margin (r : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D : Five.Box, |Five.delta D| ≤ 7*δ →
      Five.logB D ≤ rankCost r + 3*δ →
      Five.Small D r ∧ ready r 1 (3440*Five.delta D) := by
  obtain ⟨η,p,g⟩ := Metric.mem_nhds_iff.mp (enough r 1)
  have q : rankCost r < log ((r:ℝ)+1/4) :=
    log_lt_log (by positivity) (by linarith)
  let δ := min (η/8) ((log ((r:ℝ)+1/4)-rankCost r)/3)
  have a := sub_pos.mpr q
  have e : 0 < δ := by unfold δ; positivity
  refine ⟨δ,e,fun D u v => ?_⟩
  have b : Five.delta D ∈ Metric.ball (0:ℝ) η := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    linarith [show δ ≤ η/8 from min_le_left _ _]
  obtain ⟨h,c⟩ := g b
  have y : Five.logB D ≤ log ((r:ℝ)+1/4) := by
    linarith [show δ ≤ (log ((r:ℝ)+1/4)-rankCost r)/3 from min_le_right _ _]
  exact ⟨⟨h,(exp_le_exp.mpr y).trans_eq (exp_log (by positivity))⟩,c⟩

theorem rank_of_fit (c : Candidate 1 k P) (v : 0 < r) (a : 0 < s)
    (b : Five.Small (Five.box (relative P 1) s) r)
    (g : ready r 1 (3440*Five.delta (Five.box (relative P 1) s))) : finiteRank P r := by
  have w := Five.pressure_cancel P s (-(P (refPeriod 1)/1^3))
  rw [relative,Five.Small,w.1,w.2] at b
  rw [relative,w.1] at g
  have f := five_result one_pos c a v b one_pos g 0
  rw [unslide] at f
  exact ⟨s,a,f⟩

end YMCS.Marked.Stress
end
