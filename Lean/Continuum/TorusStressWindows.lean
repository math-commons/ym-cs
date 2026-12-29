import TorusStressTriangle
/-! The triangular comparisons use only fixed windows before taking the limit. Signed oscillations are allowed. -/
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
variable {G : ι → ℝ → ℝ}

def Wedges (l : Filter ι) (G : ι → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    (∀ᶠ t in 𝓝[<] (1:ℝ), ∀ᶠ i in l, wedge (G i) t ≤ ε) ∧
    (∀ᶠ t in 𝓝[>] (1:ℝ), ∀ᶠ i in l, -ε ≤ wedge (G i) t)

lemma signed_iff (p : Primitive B F) (d : Primitive F G) (c : ∀ i, OnPos (G i)) :
    Pinch l B (fun i => F i 1) ↔ Wedges l G := by
  constructor
  · intro w ε e
    obtain ⟨m,n⟩ := w ε e
    constructor
    · filter_upwards [m,Ioo_mem_nhdsLT (show (0:ℝ)<1 from one_pos)] with t b j
      filter_upwards [b] with i v
      rw [wedge_eq p d c i j.1 j.2.ne]
      linarith
    filter_upwards [n,self_mem_nhdsWithin] with t b j
    filter_upwards [b] with i v
    have r : 1 < t := j
    rw [wedge_eq p d c i (zero_lt_one.trans r) r.ne']
    linarith
  intro w ε e
  obtain ⟨m,n⟩ := w ε e
  constructor
  · filter_upwards [m,Ioo_mem_nhdsLT (show (0:ℝ)<1 from one_pos)] with t b j
    filter_upwards [b] with i v
    rw [wedge_eq p d c i j.1 j.2.ne] at v
    linarith
  filter_upwards [n,self_mem_nhdsWithin] with t b j
  filter_upwards [b] with i v
  have r : 1 < t := j
  rw [wedge_eq p d c i (zero_lt_one.trans r) r.ne'] at v
  linarith

theorem MeanLimit.triangles (w : MeanLimit l B z) (p : Primitive B F)
    (d : Primitive F G) (c : ∀ i, OnPos (G i)) :
    Tendsto (fun i => F i 1) l (𝓝 z) ↔ Wedges l G :=
  w.iff_pinch.trans (signed_iff p d c)

end YMCS.Marked.Stress
end
