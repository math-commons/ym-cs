import ReadControl

/-!
# At most d selected periods for any d bounded functions including a constant
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.InfiniteBox.Cylinder
variable {U T K H C δ ε : ℝ} {f : ℝ → ℂ} {j d : ℕ}
variable {F : ℕ → ℝ → ℂ} {A S : Finset ℕ} {P : Finset ℝ}

theorem choose_control (b : ∀ k ∈ S, ∀ t, U ≤ t → ‖F k t‖ ≤ K) :
    ∃ P, Controls S F U P := by
  induction S using Finset.induction_on generalizing F K with
  | empty =>
    exact ⟨∅,by simp [Controls,evalAt]⟩
  | @insert j S h ih =>
    obtain ⟨s,a,p⟩ := pivot_exists (b j (mem_insert_self ..))
    obtain ⟨P,i⟩ := ih (reduce_bounded p b)
    exact ⟨insert s P,i.insert_pivot h p⟩

theorem include_start (h : 0 < d) (b : ∀ k ∈ range d, ∀ t, U ≤ t → ‖F k t‖ ≤ K)
    (v : ∀ t, U ≤ t → F 0 t = 1) :
    ∃ P, U ∈ P ∧ Controls (range d) F U P := by
  have p : Pivot U (F 0) U (fun _ => 1) := by
    refine ⟨le_rfl,fun t e => ⟨by norm_num,?_⟩⟩
    rw [v t e,v _ le_rfl,one_mul]
  have e := insert_erase (mem_range.mpr h)
  rw [← e] at b ⊢
  obtain ⟨P,i⟩ := choose_control (reduce_bounded p b)
  exact ⟨insert U P,mem_insert_self ..,i.insert_pivot (by simp) p⟩

#print axioms choose_control
#print axioms include_start

end YMCS.Marked.InfiniteBox.Cylinder
