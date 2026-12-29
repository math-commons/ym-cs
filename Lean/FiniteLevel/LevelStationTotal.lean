import LevelStationAfter
/-!
# Exact price and value on the translated product
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Station
open YMCS.Torus YMCS.Torus.Vacuum
open Cut
variable {ι α γ : Type} {r C η : ℝ} {u v : ι → Colour.Triple}
  {hr : 0 < r}
variable [Fintype ι] (T : Blocks ι α r) (s : Small u v r C η)
variable [Fintype α]
def row (e : ι) := ∑ a, if e ∈ T.S a then Weak.bill (T.S a) (T.B a) else 0

theorem total (hr : 0 < r) (e : ι) :
    Weak.row (combined T s hr) e = 4 * row T e + 4 * price C η := by
  rw [Weak.row,Fintype.sum_sum_type,row,mul_sum]
  congr 1
  · apply sum_congr rfl
    intro a _
    change (if e ∈ T.S a then Weak.bill (T.S a) (4*T.B a) else 0) = _
    unfold Weak.bill
    split <;> ring
  · simp [combined,Weak.bill]

theorem value (hr : 0 < r) (x : ι → Colour.Triple) (hx : ∀ i, ‖x i‖ ≤ r) :
    (∑ a, (combined T s hr).f a x) = (∑ a, T.f a (move u v hr x)) +
      ∑ i, Cut.fee three (path u v hr i) (x i) := by
  rw [Fintype.sum_sum_type]
  simp [combined,trim_eq _ _ _ _ hx]

#print axioms value
#print axioms total

end Station

end YMCS.Level.PureGuard
