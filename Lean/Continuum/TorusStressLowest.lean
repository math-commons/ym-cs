import TorusStressSparse
/-! The lowest distinct excitation exists when there is any, with finite ground multiplicity. The empty case is stated separately. -/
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

def Edge (X : ℕ → ℝ) (d : ℕ) : Prop :=
  0 < d ∧ X d < X 0 ∧ ∀ j, j < d → X j = X 0

lemma edge_exists (h : HeatList f X) : ∃ d, Edge X d := by
  have a : ∃ n, X n < X 0 := (h.no_dust.eventually (gt_mem_nhds h.top)).exists
  have p := Nat.find_spec a
  refine ⟨Nat.find a,Nat.pos_of_ne_zero ?_,p,fun j v =>
    le_antisymm (h.2.1 (Nat.zero_le _)) (le_of_not_gt (Nat.find_min a v))⟩
  intro q
  rw [q] at p
  exact lt_irrefl _ p

lemma Edge.minimal (m : Edge X d) (e : Excited X i) : d ≤ i :=
  le_of_not_gt fun a => e.2.ne (m.2.2 i a)

lemma Edge.live (m : Edge X d) (h : HeatList f X) (e : ∃ i, Excited X i) : Excited X d := by
  obtain ⟨i,b⟩ := e
  exact ⟨b.1.trans_le (h.2.1 (m.minimal b)),m.2.1⟩

lemma Edge.bound (m : Edge X d) (h : HeatList f X) : Beyond X (jump X d) := by
  intro i b
  have y := log_le_log b.1 (h.2.1 (m.minimal b))
  unfold jump Torus.ShortTrace.energy
  linarith

theorem positive_separation (h : HeatList f X) : ∃ μ : ℝ, 0 < μ ∧ Beyond X μ := by
  obtain ⟨d,r⟩ := edge_exists h
  by_cases m : ∃ i, Excited X i
  · exact ⟨_,jump_pos (r.live h m),r.bound h⟩
  exact ⟨1,one_pos,fun i e => (m ⟨i,e⟩).elim⟩

end YMCS.Marked.Stress
end
