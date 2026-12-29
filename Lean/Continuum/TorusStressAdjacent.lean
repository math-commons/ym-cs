import TorusStressMeasured
/-! An exact test at just one shrinking interval. The left and right errors need only be bounded in one direction each. -/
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
variable {q : Mesh 1} {Q : ι → Mesh 1} {T : ι → ℝ}

def Sharp (l : Filter ι) (G : ι → ℝ → ℝ) (H : ι → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l,
    wedge (G i) (1-H i) ≤ ε ∧ -ε ≤ wedge (G i) (1+H i)

lemma Agrees.off (w : Agrees l B H z) (i : ι) :
    (0 < 1-H i ∧ 1-H i ≠ 1) ∧ (0 < 1+H i ∧ 1+H i ≠ 1) :=
  ⟨⟨sub_pos.mpr (w.1 i).2,(sub_lt_self _ (w.1 i).1).ne⟩,
    add_pos one_pos (w.1 i).1,(lt_add_of_pos_right _ (w.1 i).1).ne'⟩

theorem Agrees.sharp {G : ι → ℝ → ℝ} (w : Agrees l B H z)
    (p : Primitive B F) (d : Primitive F G) (c : ∀ i, OnPos (G i)) :
    Tendsto (fun i => F i 1) l (𝓝 z) ↔ Sharp l G H := by
  have a (i : ι) := wedge_eq p d c i (w.off i).1.1 (w.off i).1.2
  have b (i : ι) := wedge_eq p d c i (w.off i).2.1 (w.off i).2.2
  constructor
  · intro g ε e
    filter_upwards [(w.2.2.1.sub g).eventually (gt_mem_nhds (show z-z<ε by linarith)),
      (w.2.2.2.sub g).eventually (lt_mem_nhds (show -ε<z-z by linarith))] with i m n
    rw [a,b]
    exact ⟨m.le,n.le⟩
  intro g
  apply tendsto_order.mpr
  constructor
  · intro r e
    filter_upwards [g _ (half_pos (sub_pos.mpr e)),w.2.2.1.eventually
      (lt_mem_nhds (show r+(z-r)/2 < z by linarith))] with i m n
    rw [a] at m
    linarith [m.1]
  intro r e
  filter_upwards [g _ (half_pos (sub_pos.mpr e)),w.2.2.2.eventually
    (gt_mem_nhds (show z < r-(r-z)/2 by linarith))] with i m n
  rw [b] at m
  linarith [m.2]

end YMCS.Marked.Stress
end
