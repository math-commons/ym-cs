import SignedFiveRare
/-! A hard cutoff on every plaquette based in a patch. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Vacuum.Forest
variable {v : ℝ}

def alarm (N : Shape) (m : ℕ) (v : ℝ) : Set (Field N) :=
  ⋃ x : Slots m, ⋃ j : Axis, excess (atSlot N x,j) v

lemma alarm_meas (N : Shape) (m : ℕ) (v : ℝ) : MeasurableSet (alarm N m v) :=
  MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurable_excess _ _

lemma alarm_cost {U : Field N} (h : U ∈ alarm N m v) : v ≤ cost m U := by
  obtain ⟨x,y⟩ := Set.mem_iUnion.mp h
  obtain ⟨j,z⟩ := Set.mem_iUnion.mp y
  have e : v < Vacuum.defect (face U (atSlot N x) (j+1) (j+2)) := z
  exact (e.le.trans (local_face_le _ U j)).trans
    (single_le_sum (f:=fun a => pointCost U (atSlot N a)) (fun _ _ => point_pos _ _)
      (mem_univ x))

def cutTest (m : ℕ) (v : ℝ) (F : Field N → ℂ) := (alarm N m v).indicator F

lemma cut_rare (m : ℕ) (v : ℝ) (F : Field N → ℂ) : Rare m v (cutTest m v F) :=
  fun _ e => alarm_cost (Set.mem_of_indicator_ne_zero e)

lemma face_agree {U V : Field N} (a : m+1 ≤ r)
    (e : ∀ x : Site N, ∀ i : Axis, (∀ d : Axis, (x d).val < r) →
      U (x,i) = V (x,i)) (x : Slots m) (i j : Axis) :
    face U (atSlot N x) i j = face V (atSlot N x) i j := by
  have y (d : Axis) : (atSlot N x d).val < m := by
    rw [atSlot,ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (x d).isLt
  have t (b d : Axis) : (Torus.step (atSlot N x) b d).val < r := by
    have z := y d
    by_cases h : d = b
    · subst d
      rw [Torus.step,Pi.add_apply,Pi.single_eq_same,ZMod.val_add,ZMod.val_one_eq_one_mod]
      exact (Nat.mod_le _ _).trans_lt (by have q := Nat.mod_le 1 (N b).val; omega)
    simpa [Torus.step,h] using (z.trans_le (by omega : m ≤ r))
  simp only [face,e _ _ (t i),e _ _ (t j),e _ _ (fun d => (y d).trans_le (by omega))]

lemma Box.cut (h : Box r F) (a : m+1 ≤ r) (v : ℝ) : Box r (cutTest m v F) := by
  refine ⟨h.meas.indicator (alarm_meas _ _ _),?_,?_⟩
  · intro U
    by_cases d : U ∈ alarm N m v
    · simpa only [cutTest,Set.indicator_of_mem d] using h.small U
    simp [cutTest,d]
  intro U V e
  have g : U ∈ alarm N m v ↔ V ∈ alarm N m v := by
    simp only [alarm,Set.mem_iUnion,excess,Set.mem_setOf_eq,face_agree a e]
  simp only [cutTest,Set.indicator,g,h.localize _ _ e]

end YMCS.Marked.Shell.LocalPhase
end
