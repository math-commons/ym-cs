import TorusStressPowers
/-! Every finite cutoff has a single ordered list representing all positive time powers starting at two. -/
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

def TwoStep (F : ℕ → ℝ) (X : ℕ → ℝ) : Prop :=
  (∀ i, 0 ≤ X i) ∧ Antitone X ∧ ∀ n : ℕ, 2 ≤ n →
    HasSum (fun i => X i ^ n) (exp (F n))

lemma list_from_moments {F : ℕ → ℝ} (w : Moments (fun n => exp (F n))) :
    ∃ X, TwoStep F X := by
  obtain ⟨Z,v,p⟩ := w
  choose W a using fun j => (v j).padded
  obtain ⟨C,h⟩ := (p 1 one_pos).bddAbove_range
  have y (i : ℕ) : Z i 1 ≤ C := h (Set.mem_range_self i)
  obtain ⟨X,b,d,φ,m,c⟩ := ordered_select a y
  exact ⟨X,b,d,fun n u => moment_pass a y m c u (p n (by omega))⟩

theorem axis_list {F : ℕ → ℝ} (w : AxisTrace F) : ∃ X, TwoStep F X := by
  apply list_from_moments
  simpa using w 0

def stepList (q : Mesh 1) (k : ℤ) (m j : ℕ) :=
  (axis_list (panel_axis q k m j)).choose

lemma step_valid (q : Mesh 1) (k : ℤ) (m j : ℕ) :
    TwoStep (fun n => panel q k n m j) (stepList q k m j) :=
  (axis_list (panel_axis q k m j)).choose_spec

end YMCS.Marked.Stress
end
