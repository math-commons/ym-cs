import TorusStressThreeWidth
/-! At large sizes the integer asymptotic determines the doubled trace ratio strictly inside the test threshold. -/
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
local notation "E" => LimitRank.excess

lemma ratio_small (p : 0 < d) (b : d ≤ r) (e : 0 < ε)
    (j : 4*ε ≤ rankCost r - log d)
    (h : |E (rect P) z B x y - log d| < ε)
    (w : |E (rect P) z (2*B) x y - log d| < ε) :
    effective (slice P x y) B < (r:ℝ)+1/8 := by
  have l : (0:ℝ) < r := by exact_mod_cast (p.trans_le b)
  rw [effective,← exp_log (by positivity : (0:ℝ) < r+1/8),exp_lt_exp]
  change 2 * rect P B x y - rect P (2*B) x y < rankCost r
  have i := (abs_lt.mp h).2
  have o := (abs_lt.mp w).1
  unfold LimitRank.excess at i o
  linarith only [i,o,j,e]

theorem three_back (c : Candidate 1 k P) (w : finiteRank P r) (a : 2 ≤ K) :
    TripleTime k r K := by
  obtain ⟨z,d,μ,p,b,_,u,_⟩ := unit_result c w
  have f := (relative_data c).2
  have i : (0:ℝ) < d := by exact_mod_cast p
  have j : log d < rankCost r :=
    log_lt_log i (by linarith only [show (d:ℝ) ≤ r by exact_mod_cast b])
  let ε := (rankCost r - log d)/4
  have e : 0 < ε := by unfold ε; linarith
  obtain ⟨B,h,v⟩ := ((u K ε e).and (eventually_gt_atTop 0)).exists
  have t := mul_le_mul_of_nonneg_right a v.le
  have g : B ≤ K*B := by linarith
  refine ⟨B,v,fun x y m => ?_⟩
  obtain ⟨l,n⟩ := three_mem g m
  have o := ratio_small p b e (by unfold ε; linarith)
    (h B ⟨le_rfl,g⟩ _ l _ n) (h (2*B) ⟨by linarith,t⟩ _ l _ n)
  have r₁ := v.trans_le l.1
  have r₂ := v.trans_le n.1
  letI : (cutFilter x y B).NeBot := thermal_samples one_pos _ (cell_live v r₁ r₂)
  exact ((doubled_limit f v r₁ r₂).eventually (gt_mem_nhds o)).frequently.mono
    (fun _ a => a.le)

theorem three_criterion (v : 0 < r) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (k : ℤ) (P : Period → ℝ), Candidate 1 k P →
      (TripleTime k r K ↔ finiteRank P r) ∧ (finiteRank P r ↔ LargeVolumes k r) := by
  obtain ⟨K,a,h⟩ := triple_width v
  exact ⟨K,a,fun k P c => ⟨⟨h k P c,fun w => three_back c w a⟩,rank_iff_decay c v⟩⟩

end YMCS.Marked.Stress
end
