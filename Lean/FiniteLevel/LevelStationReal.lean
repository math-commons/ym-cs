import LevelStationBlocks
/-!
# Measurability from analyticity only on the enlarged closed box
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Contour YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
def trim (u v : ι → Colour.Triple) (hr : 0 < r) (x : ι → Colour.Triple) :=
  move u v hr (fun i => Weak.cut r (x i))

omit [Fintype ι] in
lemma trim_eq (u v : ι → Colour.Triple) (hr : 0 < r) (x : ι → Colour.Triple)
    (hx : ∀ i, ‖x i‖ ≤ r) : trim u v hr x = move u v hr x := by
  unfold trim
  congr 1
  exact funext fun i => if_pos (hx i)

omit [Fintype ι] in
include s in
lemma trim_le (hr : 0 < r) (x : ι → Colour.Triple) (i : ι) :
    ‖trim u v hr x i‖ ≤ 2*r :=
  (s.move_le hr _ i).trans (mul_le_mul_of_nonneg_left (Weak.cut_size hr _) zero_le_two)

include s in
lemma measured (hr : 0 < r) (a : α) :
    Measurable (fun x => T.f a (trim u v hr x)) := by
  let K : Set (ι → Cut.Space) := {Y | ∀ i, ‖Y i‖ ≤ 2*r}
  have c : ContinuousOn (T.f a) K :=
    fun y hy => (T.reg a y hy).continuousAt.continuousWithinAt
  have m : Measurable (trim u v hr) :=
    measurable_pi_lambda _ fun i => (continuous_offset (path u v hr i)).measurable.comp
      ((Weak.cut_meas r).comp (measurable_pi_apply i))
  exact c.restrict.measurable.comp (m.subtype_mk (p:=fun x => x ∈ K) (h:=trim_le s hr))

#print axioms measured

end Station

end YMCS.Level.PureGuard
