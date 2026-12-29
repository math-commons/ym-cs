import LevelGroupCollect
/-!
# The support regrouping has exactly the original incidence cost
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
def due (i : ι) (a : α) := if i ∈ T.S a then Weak.bill (T.S a) ‖c a‖ else 0

omit [Fintype ι] in
lemma on_support (i : ι) (d : Addr ι) :
    (∑' a : At T d, due T c i a.val) =
    if i ∈ d.val then Weak.bill d.val (normAt T c d) else 0 := by
  have e (a : At T d) : T.S a.val = d.val := congrArg Subtype.val a.property
  simp only [due,e,Weak.bill,normAt]
  split
  · simp only [tsum_mul_left]
  · simp

theorem bill_eq (hr : 0 < r) (q : Summable (fun a => ‖c a‖))
    (i : ι) (h : Summable (due T c i)) :
    Source.bill (collect T c hr q) i * r^2 = ∑' a, due T c i a := by
  have g := h.hasSum.tsum_fiberwise (addr T)
  rw [← g.tsum_eq,tsum_fintype,Source.bill,sum_mul]
  apply sum_congr rfl
  intro d _
  change _ = ∑' a : At T d, due T c i a.val
  rw [on_support]
  change (if i ∈ d.val then Weak.bill d.val (normAt T c d / r^2) else 0) * r^2 = _
  unfold Weak.bill
  split
  · rw [mul_assoc,mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
  · rw [zero_mul]

#print axioms bill_eq

end Group

end YMCS.Level.PureGuard
