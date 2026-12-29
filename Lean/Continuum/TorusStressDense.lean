import TorusStressShapes
/-! Every open spatial region contains a smaller region with a common separation above the entire ground space. -/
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
variable {X : ℕ → ℝ} {i j d : ℕ} {μ c C : ℝ}
variable {S : Spectrum (rect P)} {z₀ : ℝ × ℝ} {V : Region}

lemma least_count (S : Spectrum (rect P)) (e : V.Nonempty) :
    ∃ w ∈ V, ∀ v ∈ V, groundCount S w ≤ groundCount S v := by
  obtain ⟨z,h⟩ := e
  have a : ∃ n, ∃ w ∈ V, groundCount S w = n := ⟨_,z,h,rfl⟩
  obtain ⟨w,b,c⟩ := Nat.find_spec a
  exact ⟨w,b,fun v p => c.le.trans (Nat.find_min' a ⟨v,p,rfl⟩)⟩

theorem stable_dense (h : Regular P) (S : Spectrum (rect P)) :
    spatial ⊆ closure (stableShapes S) := by
  intro z e
  refine mem_closure_iff.mpr fun V p q => ?_
  obtain ⟨w,⟨a,b⟩,d⟩ := least_count S (show (V ∩ spatial).Nonempty from ⟨z,q,e⟩)
  refine ⟨w,a,(stable_iff h S b).mpr ?_⟩
  filter_upwards [p.mem_nhds a,spatial_open.mem_nhds b,(family_at h S b).upper]
    with v j k n
  exact le_antisymm n (d v ⟨j,k⟩)

theorem dense_bound (h : Regular P) (S : Spectrum (rect P)) (p : IsOpen V)
    (e : (V ∩ spatial).Nonempty) :
    ∃ U : Region, IsOpen U ∧ U.Nonempty ∧ U ⊆ V ∩ spatial ∧
      ∃ μ : ℝ, 0 < μ ∧ ∀ w ∈ U, Beyond (atShape S w) μ := by
  obtain ⟨z,a,b⟩ := e
  obtain ⟨w,m,r,μ,g,q⟩ := mem_closure_iff.mp (stable_dense h S b) V p a
  obtain ⟨U,y,u,j⟩ := mem_nhds_iff.mp q
  exact ⟨U ∩ (V ∩ spatial),u.inter (p.inter spatial_open),⟨w,j,m,r⟩,
    Set.inter_subset_right,μ,g,fun _ l => y l.1⟩

end YMCS.Marked.Stress
end
