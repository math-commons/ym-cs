import TorusStressOneTime
/-! The common large-volume tail forces the single-time rank bound for every fixed aspect ratio. -/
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

lemma LargeVolumes.one_time (v : LargeVolumes k r) (a : 1 ≤ K) :
    OneTime k r K := by
  obtain ⟨d,μ,C,u,h,p,_,w⟩ := v
  have g := w (3*K) (by linarith)
  obtain ⟨B,q,i,b⟩ := (g.and ((eventually_gt_atTop 0).and
    ((tail_fades p C).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))))).exists
  have m := show 0 < 3*B by positivity
  have l (z : ℝ) (j : z ∈ Set.Icc (3*B) (K*(3*B))) : z ∈ Set.Icc B (3*K*B) :=
    ⟨by linarith [j.1],by linarith [j.2]⟩
  refine ⟨3*B,m,fun x e y f => ?_⟩
  have c := q.along (show (x,y) ∈ squareRegion B (3*K) from ⟨l x e,l y f⟩) (3*B)
  have t : Tendsto (fun q : Mesh 1 => q.a*(q.sides 2).val)
      (cutFilter x y (3*B)) (𝓝 (3*B)) :=
    tendsto_pi_nhds.mp (mesh_axes (cell (3*B) x y)).2 2
  letI : (cutFilter x y (3*B)).NeBot :=
    thermal_samples one_pos _ (cell_live m (m.trans_le e.1) (m.trans_le f.1))
  apply Eventually.frequently
  filter_upwards [c,t.eventually (lt_mem_nhds (show 2*B < 3*B by linarith)),
    ((t.const_mul (-μ)).rexp.const_mul C).eventually (gt_mem_nhds b)] with q h₁ h₂ h₃
  exact (raw_trapped k q d (q.counts 2)).2.trans
    (add_le_add (by exact_mod_cast h) ((h₁ _ h₂.le).trans h₃.le))

theorem rank_iff_decay (c : Candidate 1 k P) (v : 0 < r) :
    finiteRank P r ↔ LargeVolumes k r := by
  obtain ⟨K,a,h⟩ := rank_width v
  exact ⟨expanding_of_rank c,fun w => h k P c (w.one_time a)⟩

end YMCS.Marked.Stress
end
