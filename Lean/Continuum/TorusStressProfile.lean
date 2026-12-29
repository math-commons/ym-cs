import TorusStressBracket
/-! The normalized scalar profile as a jointly continuous family of heat traces. -/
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

variable {T X Y U : ι → ℝ}
variable {β : ℝ} {q : Mesh 1}

def rect (P : Period → ℝ) : Five.Box := fun t x y => P (cell t x y)

structure Regular (P : Period → ℝ) : Prop where
  continuous : ContinuousOn P sizes
  trace : Five.Trace (rect P)

lemma relative_data (c : Candidate 1 k P) :
    Regular (relative P 1) ∧ Replicas.Profile k (relative P 1) := by
  have d : ContinuousOn (relative P 1) sizes := by
    obtain ⟨_,_,_,_,e⟩ := c
    exact e.1.add (by unfold massVol; fun_prop)
  have e := Five.actual_trace one_pos c one_pos (-(P (refPeriod 1)/1^3))
  have a : Five.Trace (rect (relative P 1)) := by
    have b : rect (relative P 1) = Five.box (relative P 1) 1 := by
      funext t x y
      simp only [rect,Five.box,mul_one]
    rw [b]
    exact e
  refine ⟨⟨d,a⟩,d,fun L v => ?_⟩
  have m := Five.mesh_log one_pos c one_pos v
    (show Tendsto (id : Mesh 1 → Mesh 1) (approach thermalNode L) (approach thermalNode L) from tendsto_id)
  refine m.congr fun q => ?_
  rw [balance_eq q k one_pos,inv_one]
  rfl

lemma actual (k : ℤ) : ∃ P, Regular P ∧ Replicas.Profile k P := by
  obtain ⟨P,c,_⟩ := Descent.common_profile k (show (0:ℝ)<1 from one_pos)
  exact ⟨_,relative_data c⟩

lemma cell_limit (d : Tendsto T l (𝓝 t)) (b : Tendsto X l (𝓝 x))
    (c : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => cell (T i) (X i) (Y i)) l (𝓝 (cell t x y)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  fin_cases j
  · exact b
  · exact c
  exact d

lemma Regular.values (h : Regular P) (p : 0 < t) (r : 0 < x) (s : 0 < y)
    (d : Tendsto T l (𝓝 t)) (b : Tendsto X l (𝓝 x)) (c : Tendsto Y l (𝓝 y)) :
    Tendsto (fun i => rect P (T i) (X i) (Y i)) l (𝓝 (rect P t x y)) := by
  refine (h.continuous _ (cell_live p r s)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨cell_limit d b c,?_⟩)
  filter_upwards [d.eventually (lt_mem_nhds p),b.eventually (lt_mem_nhds r),
    c.eventually (lt_mem_nhds s)] with i e f g
  exact cell_live e f g

end YMCS.Marked.Stress
end
