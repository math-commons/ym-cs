import TorusStressOptimal
/-! Select genuine responses inside the chosen intervals. Their positions use a mean value argument. -/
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

variable {B F : ι → ℝ → ℝ} {M : ι → ℝ}
variable {N : ι → ℕ} {H : ι → ℝ}

def Sides (l : Filter ι) (F : ι → ℝ → ℝ) (H : ι → ℝ) (z : ℝ) : Prop :=
  ∃ s t : ι → ℝ,
    (∀ i, s i ∈ Set.Ioo (1-H i) 1 ∧ t i ∈ Set.Ioo 1 (1+H i)) ∧
    Tendsto s l (𝓝 1) ∧ Tendsto t l (𝓝 1) ∧
    Tendsto (fun i => F i (s i)) l (𝓝 z) ∧ Tendsto (fun i => F i (t i)) l (𝓝 z)

theorem Agrees.inside (w : Agrees l B H z) (p : Primitive B F) : Sides l F H z := by
  have a (i : ι) : ∃ x ∈ Set.Ioo (1-H i) 1, F i x = chord (B i) (1-H i) := by
    obtain ⟨c,u,v⟩ := p.sample i (sub_pos.mpr (w.1 i).2) (sub_lt_self _ (w.1 i).1)
    rw [← slope_def_field,slope_comm,slope_def_field] at v
    exact ⟨c,u,v⟩
  have b (i : ι) : ∃ x ∈ Set.Ioo 1 (1+H i), F i x = chord (B i) (1+H i) :=
    p.sample i one_pos (lt_add_of_pos_right _ (w.1 i).1)
  choose s c d using a
  choose t g j using b
  refine ⟨s,t,fun i => ⟨c i,g i⟩,?_,?_,w.2.2.1.congr fun i => (d i).symm,
    w.2.2.2.congr fun i => (j i).symm⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le w.ends.1 tendsto_const_nhds
      (fun i => (c i).1.le) (fun i => (c i).2.le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds w.ends.2
    (fun i => (g i).1.le) (fun i => (g i).2.le)

end YMCS.Marked.Stress
end
