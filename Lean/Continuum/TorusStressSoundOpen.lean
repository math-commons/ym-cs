import TorusStressPulse
/-! A positive signal persists on an open neighborhood and through changes in the time coordinate. -/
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

open Five.Exterior Real
variable {X Y Z : ℕ → ℝ} {h : ℝ → ℝ} {V : Region} {w : ℝ × ℝ}

lemma pulse_cont (h : Regular P) (e : w ∈ spatial) (p : 0 < t) :
    Tendsto (fun z => contrast (along P z) t) (𝓝 w) (𝓝 (contrast (along P w) t)) := by
  have u (r : ℝ) (m : 0 < r) : Tendsto (fun z => along P z r) (𝓝 w) (𝓝 (along P w r)) :=
    h.values m e.1 e.2 tendsto_const_nhds continuous_fst.continuousAt continuous_snd.continuousAt
  exact (((u t p).add (u (t+2) (by positivity))).sub
    ((u (t+1) (by positivity)).const_mul 2)).rexp.sub_const 1

lemma sound_open (h : Regular P) : IsOpen (sounds P) := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro z ⟨e,q⟩
  filter_upwards [spatial_open.mem_nhds e,
    (pulse_cont h e one_pos).eventually (lt_mem_nhds q)] with v a b
  exact ⟨a,b⟩

lemma cut_sound (f : Replicas.Profile k P) (d : Five.Trace (rect P))
    (e : w ∈ spatial) (p : 0 < t) :
    PositiveAt (cutFilter w.1 w.2) (fun _ => cutSignal k) t ↔ w ∈ sounds P := by
  have h := (d.lists e.1 e.2).choose_spec
  exact ((cut_reads f e.1 e.2).excited h p).trans
    ((signal_iff h p).symm.trans (sound_iff d e p).symm)

end YMCS.Marked.Stress
end
