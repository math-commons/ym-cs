import TorusStressPinch
/-! One-sided control of changes at the base point is sufficient. It does not bound the opposite excursion. -/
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

def NoDrop (l : Filter ι) (F : ι → ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in l,
    (∀ u ∈ Set.Ioo (1-δ) 1, F i u ≤ F i 1 + ε) ∧
    (∀ u ∈ Set.Ioo 1 (1+δ), F i 1 ≤ F i u + ε)

def Primitive (B F : ι → ℝ → ℝ) : Prop :=
  ∀ i, ∀ u, 0 < u → HasDerivAt (B i) (F i u) u

lemma Primitive.sample (p : Primitive B F) (i : ι) (a : 0 < x) (b : x < y) :
    ∃ s ∈ Set.Ioo x y, F i s = (B i y - B i x) / (y-x) :=
  exists_hasDerivAt_eq_slope (B i) (F i) b
    (fun _ j => (p i _ (a.trans_le j.1)).continuousAt.continuousWithinAt)
    (fun _ j => p i _ (a.trans j.1))

lemma NoDrop.pinch (h : NoDrop l F) (p : Primitive B F) :
    Pinch l B (fun i => F i 1) := by
  intro ε e
  obtain ⟨δ,a,b⟩ := h ε e
  constructor
  · filter_upwards [Ioo_mem_nhdsLT (show 1-δ < 1 by linarith),
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono nhdsWithin_le_nhds] with u j g
    filter_upwards [b] with i v
    obtain ⟨s,m,f⟩ := p.sample i g j.2
    rw [← slope_def_field,slope_comm,slope_def_field] at f
    rw [chord,← f]
    exact v.1 s ⟨j.1.trans m.1,m.2⟩
  filter_upwards [Ioo_mem_nhdsGT (show (1:ℝ) < 1+δ by linarith)] with u j
  filter_upwards [b] with i v
  obtain ⟨s,m,f⟩ := p.sample i one_pos j.1
  rw [chord,← f]
  exact v.2 s ⟨m.1,m.2.trans j.2⟩

end YMCS.Marked.Stress
end
