import LoopMarkedSource

/-!
# The number of high sites actually sampled in a single occurrence coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

def used (m : α →₀ ℕ) : Finset ι :=
  m.support.biUnion fun a => Finset.univ.image (V.loc a)

lemma order_add (i j : α →₀ ℕ) :
    highOrder V (i+j) = highOrder V i + highOrder V j :=
  Finsupp.sum_add_index' (fun _ => mul_zero _) (fun _ => Nat.mul_add _)

lemma order_unit (a : α) : highOrder V (Finsupp.single a 1) = V.p a := by
  rw [highOrder,Finsupp.sum_single_index (by simp),mul_one]

lemma tally_le : tally m ≤ highOrder V m := by
  exact sum_le_sum (s:=m.support) fun i _ => Nat.le_mul_of_pos_left _ (V.pos i)

lemma count_le : m.support.card ≤ highOrder V m := by
  refine le_trans ?_ (tally_le V m)
  calc
    m.support.card = ∑ _i ∈ m.support, 1 := by simp
    _ ≤ tally m := sum_le_sum fun i hi =>
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)

lemma price_le {a : α} (ha : a ∈ m.support) : V.p a ≤ highOrder V m := by
  refine le_trans ?_ (single_le_sum (f:=fun i => V.p i * m i) (fun _ _ => Nat.zero_le _) ha)
  exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))

lemma slot_count (a : α) : V.d a ≤ 3*V.p a := by
  have u := V.pos a
  rcases V.extra a with h|h <;> omega

lemma used_count : (used V m).card ≤ 3 * highOrder V m := by
  rw [highOrder,Finsupp.sum,mul_sum]
  apply (card_biUnion_le).trans
  apply sum_le_sum
  intro i hi
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fin]
  exact (slot_count V i).trans (Nat.mul_le_mul_left _
    (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))))

lemma used_slot {a : α} (ha : a ∈ m.support) (i : Fin (V.d a)) :
    V.loc a i ∈ used V m :=
  mem_biUnion.mpr ⟨a,ha,mem_image_of_mem _ (mem_univ _)⟩

lemma used_present (h : 0 < highOrder V m) : (used V m).Nonempty := by
  have e : m ≠ 0 := by rintro rfl; simp [highOrder] at h
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr e
  exact ⟨_,used_slot V m hi ⟨0,V.count i⟩⟩

#print axioms order_add
#print axioms order_unit
#print axioms tally_le
#print axioms count_le
#print axioms price_le
#print axioms used_count
#print axioms used_present
end YMCS.Torus.WilsonLoop.Marked.High
