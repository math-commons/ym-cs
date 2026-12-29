import TorusStressAllRays
/-! Under finite scalar rank, an excitation somewhere is equivalent to a nonzero one-layer measurement somewhere. -/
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
variable {S : Spectrum (rect P)} {d : ℕ}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {r : ℕ} {A : ℝ}

lemma flat_volume (n : ¬sheetWitness k) (f : Replicas.Profile k P) (h : Regular P)
    (w : Result (rect P) r) : volumeForm P := by
  obtain ⟨z,d,μ,a,_,_,u,_⟩ := w
  refine ⟨d,rect P 1 1 1 - log d,a,fun t x y p b c => ?_⟩
  have e := pressure_ray u p b c
  have i : Tendsto (fun R : ℝ => pressure P (cell t x y) (1/R)) atTop
      (𝓝 (pressure P (cell t x y) 1)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R q
    exact (pressure_flat n f h (cell_live p b c) (one_div_pos.mpr q)).symm
  have o := tendsto_nhds_unique i e
  have m : (fun _ : Axis => (1:ℝ)) = cell 1 1 1 := by
    funext j
    fin_cases j <;> rfl
  simp only [pressure,div_one,Fin.prod_univ_three,
    show cell t x y 0 = x from rfl,show cell t x y 1 = y from rfl,
    show cell t x y 2 = t from rfl,m] at o
  unfold rect
  linarith only [o]

def anySignal (k : ℤ) :=
  ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ PositiveAt (cutFilter x y) (fun _ => cutSignal k) 1

lemma any_iff (f : Replicas.Profile k P) (h : Regular P) :
    anySignal k ↔ (sounds P).Nonempty := by
  constructor
  · rintro ⟨x,y,p,q,m⟩
    exact ⟨(x,y),(cut_sound f h.trace (w:=(x,y)) ⟨p,q⟩ one_pos).mp m⟩
  rintro ⟨w,b⟩
  exact ⟨w.1,w.2,b.1.1,b.1.2,(cut_sound f h.trace b.1 one_pos).mpr b⟩

theorem force_iff (c : Candidate 1 k P) (w : finiteRank P r) :
    sheetWitness k ↔ anySignal k := by
  obtain ⟨h,f⟩ := relative_data c
  rw [any_iff f h]
  exact ⟨fun a => a.live f h,fun a => by
    by_contra n
    exact volume_quiet (flat_volume n f h (unit_result c w)) a⟩

end YMCS.Marked.Stress
end
