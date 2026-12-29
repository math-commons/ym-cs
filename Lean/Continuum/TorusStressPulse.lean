import TorusStressTwoLines
/-! If an open patch has no signal then every spatial pair has no signal at any time. -/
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

lemma quiet_local (d : Five.Trace D) (p : 0 < t) (e : w ∈ spatial)
    (b : ∀ᶠ z in 𝓝 w, quiet D t z.1 z.2)
    (i : 0 < x) (j : 0 < y) : quiet D t x y := by
  apply quiet_h d p e.1 j _ i
  have u : Tendsto (fun z => (z,w.2)) (𝓝 w.1) (𝓝 w) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [u.eventually (eventually_eventually_nhds.mpr b),
    lt_mem_nhds (show 0 < w.1 from e.1)] with z m a
  have h : Tendsto (fun v => (z,v)) (𝓝 w.2) (𝓝 (z,w.2)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  exact quiet_v d p a e.2 (h.eventually m) j

def sounds (P : Period → ℝ) : Region :=
  {z | z ∈ spatial ∧ 0 < contrast (along P z) 1}

lemma sound_iff (d : Five.Trace (rect P)) (e : w ∈ spatial) (p : 0 < t) :
    w ∈ sounds P ↔ 0 < contrast (along P w) t := by
  have b : HeatList (along P w) _ := (d.lists e.1 e.2).choose_spec
  exact (and_iff_right e).trans ((signal_iff b one_pos).trans (signal_iff b p).symm)

lemma sound_dense (d : Five.Trace (rect P)) (a : (sounds P).Nonempty) :
    spatial ⊆ closure (sounds P) := by
  intro z e
  refine _root_.mem_closure_iff.mpr ?_
  intro V v m
  by_contra b
  have n : ∀ᶠ w in 𝓝 z, quiet (rect P) 1 w.1 w.2 := by
    filter_upwards [v.mem_nhds m,spatial_open.mem_nhds e] with w i j
    refine quiet_iff.mpr (le_antisymm (le_of_not_gt ?_)
      (contrast_nonneg (d.lists j.1 j.2).choose_spec one_pos))
    exact fun q => b ⟨w,i,j,q⟩
  obtain ⟨w,u,t⟩ := a
  exact t.ne' (quiet_iff.mp (quiet_local d one_pos e n u.1 u.2))

end YMCS.Marked.Stress
end
