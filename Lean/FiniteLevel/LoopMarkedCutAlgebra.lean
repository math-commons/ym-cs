import LoopMarkedPhysicalRoot

/-!
# Commuting deletions and their linearity on completed activity lists
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open YMCS.Occurrence YMCS.AbsoluteSeries YMCS.LocalRoot YMCS.RootError

open YMCS.AbsoluteComposition YMCS.SpatialCost
variable {K I : Type} (A B : Set K) (F G : Series K) (y : ℝ)

lemma cut_comm : cut A (cut B F) = cut B (cut A F) := by
  apply YMCS.Degrees.same
  intro n
  simp only [cut,retain_entry]
  split <;> split <;> rfl

lemma cut_touch : cut A (touch B F) = touch B (cut A F) := by
  apply YMCS.Degrees.same
  intro n
  simp only [cut,retain_entry,touch_entry]
  split <;> split <;> rfl

lemma touch_comm : touch A (touch B F) = touch B (touch A F) := by
  apply YMCS.Degrees.same
  intro n
  simp only [touch_entry]
  split <;> split <;> rfl

lemma cut_linear : cut A (F + y • G) = cut A F + y • cut A G := by
  apply YMCS.Degrees.same
  intro n
  simp only [cut,retain_entry,AbsoluteSeries.add,AbsoluteSeries.scale]
  split <;> simp

lemma touch_linear : touch A (F + y • G) = touch A F + y • touch A G := by
  unfold touch
  rw [cut_linear,smul_sub]
  abel

lemma cut_sum [Fintype I] (f : I → Series K) :
    cut A (∑ i, f i) = ∑ i, cut A (f i) := by
  apply YMCS.Degrees.same
  intro n
  have k (g : I → Series K) : entry n (∑ i, g i) = ∑ i, entry n (g i) :=
    map_sum (projection n) _ _
  simp only [cut,retain_entry,k]
  split <;> simp

lemma apart_sum {n : ℕ} (f : Fin n → Series K) (b : I → Set K) (i : I) :
    (∑ j, apart f b i j) = cut (b i) (∑ j, f j) := (cut_sum _ _).symm

lemma touch_cost (w : Weight (K →₀ ℕ)) : cost w (touch A F) ≤ cost w F := by
  have t : touch A F = retain (fun i => ¬misses A i) F := by
    apply YMCS.Degrees.same
    intro n
    rw [touch_entry,retain_entry]
    split <;> simp_all
  rw [t]
  exact retain_price _ _ _

#print axioms cut_comm
#print axioms cut_touch
#print axioms touch_comm
#print axioms cut_linear
#print axioms touch_linear
#print axioms cut_sum
#print axioms apart_sum
#print axioms touch_cost
end YMCS.Torus.WilsonLoop.Marked
