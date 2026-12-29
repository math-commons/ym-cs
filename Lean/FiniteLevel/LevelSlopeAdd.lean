import LevelSlopeZero
/-!
# Addition of analytic expansions with explicit slope at zero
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
theorem add {γ : Type} [Fintype α] [Fintype γ] (U : Input ι α r) (V : Input ι γ r) :
    grad (blend U V 1) 0 = grad U 0 + grad V 0 := by
  funext i j
  simp only [grad,Source.dual,Source.collect,Fintype.sum_sum_type,blend,Sum.elim_inl,Sum.elim_inr,
    one_mul,_root_.sum_apply,_root_.add_apply,ContinuousLinearMap.comp_apply,Pi.add_apply]

theorem merge {b a : ℝ} {H L : Modes l M → ℂ}
    (hr : 0 < r) (f : Quantity.Linear a r 0 H) (g : Quantity.Linear b r C L)
    (price : a + b ≤ ε) :
    Quantity.Linear ε r C (fun x => H x + L x) := by
  obtain ⟨A,_,V,w,c,e,t,f₀,h⟩ := f
  obtain ⟨D,_,W,y,d,v,u,g₀,j⟩ := g
  refine ⟨A ⊕ D,inferInstance,blend V W 1,w+y,c+d,?_,?_,?_,?_⟩
  · intro i
    rw [blend_bill,norm_one,one_mul]
    exact (add_le_add (e i) (v i)).trans price
  · exact (norm_add_le _ _).trans ((add_le_add t u).trans
      (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right price hr.le))
  · rw [add,add_add_add_comm,norm_le_zero_iff.mp f₀,zero_add]
    exact g₀
  intro x hx
  change H x + L x = _
  rw [eval_blend,field_add,h x hx,j x hx]
  ring

#print axioms add
#print axioms merge

end Slope

end YMCS.Level.PureGuard
