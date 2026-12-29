import LevelGroupPaid
/-!
# Exact representation of the countable physical monomials on the closed real product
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
open Slice Forest Comparison.Window

variable {l : ℕ+} {M : Shape}
  {V : Words (Free l M) α} {c : α → ℂ}

def point (r : ℝ) (x : ι → Colour.Triple) := scale r (realIn x)

lemma point_le (hr : 0 < r) {x : Modes l M} (h : x ∈ balls l M r) :
    ‖point r x‖ ≤ 1 := by
  have k : ‖realIn x‖ ≤ r :=
    (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => (Cut.short _).trans (by simpa using h i)
  exact (scale_lt hr (show ‖realIn x‖ < 5*r by linarith)).le

theorem Paid.represents (h : Paid V c (ε*r^2)) (he : 0 ≤ ε) (hr : 0 < r) :
    Source.Represents ε r (fun x => read V c (point r x)) := by
  refine ⟨Addr (Free l M),inferInstance,collect V c hr h.abs,0,0,h.bound hr,?_,?_⟩
  · rw [norm_zero]
    positivity
  intro x hx
  have t : field 0 (realIn x) = 0 := by simp [field,Cut.dot]
  rw [t,zero_add,zero_add]
  exact by_support V c _ (point_le hr hx) h.abs

#print axioms Paid.represents

end Group

end YMCS.Level.PureGuard
