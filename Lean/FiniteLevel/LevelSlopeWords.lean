import LevelSlopeAdd
/-!
# Only the low-order row contributes to the linear price
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Slope
open Group Quantity
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
open Slice Forest Comparison.Window
variable {l : ℕ+} {M : Shape}
  {V : Words (Free l M) α} {c : α → ℂ}
theorem from_words (h : Paid V c (ε*r^2)) (he : 0 ≤ ε) (hr : 0 < r)
    (u : ‖grad (Group.collect V c hr h.abs) 0‖ ≤ C) :
    Quantity.Linear ε r C (fun x => Group.read V c (point r x)) := by
  refine ⟨Addr (Free l M),inferInstance,Group.collect V c hr h.abs,0,0,h.bound hr,?_,
    by simpa only [zero_add] using u,?_⟩
  · rw [norm_zero]
    positivity
  intro x hx
  have t : field 0 (realIn x) = 0 := by simp [field,Cut.dot]
  rw [t,zero_add,zero_add]
  exact by_support V c _ (point_le hr hx) h.abs

theorem light (h : Paid V c (ε*r^2)) (he : 0 ≤ ε) (hr : 0 < r) :
    Quantity.Linear ε r (2*ε*r) (fun x => Group.read V c (point r x)) :=
  from_words h he hr (Source.size _ (h.bound hr) he hr (by simpa using hr.le))

theorem heavy (h : Paid V c (ε*r^2)) (he : 0 ≤ ε) (hr : 0 < r)
    (n : ∀ a, V.d a = 1 → c a = 0) (L : ℂ →L[ℝ] ℂ) (k : ∀ z, ‖L z‖ ≤ ‖z‖) :
    Quantity.Linear ε r 0 (fun x => L (Group.read V c (point r x))) := by
  have t : Paid V (L ∘ c) (ε*r^2) := h.smaller fun _ => k _
  have a := stationary V (c:=L ∘ c) hr t.abs (fun i y => by simp [n i y])
  obtain ⟨A,_,u,q,b,m,f,o,e⟩ := from_words t he hr (C:=0) (by rw [a,norm_zero])
  refine ⟨A,inferInstance,u,q,b,m,f,o,?_⟩
  intro x hx
  have j := L.hasSum (Group.summable V c (point_le hr hx) h.abs).hasSum
  exact j.tsum_eq.symm.trans ((tsum_congr (map_term V L x)).trans (e x hx))

#print axioms heavy
#print axioms light

end Slope

end YMCS.Level.PureGuard
