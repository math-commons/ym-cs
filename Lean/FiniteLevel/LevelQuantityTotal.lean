import LevelQuantityRange
/-!
# A volume estimate from the row budget
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Quantity
open Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
theorem total (h : ∀ i, bill T i ≤ ε) : ∑ a, T.B a ≤ Fintype.card ι * ε := by
  have e := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  refine le_trans ?_ e
  simp only [bill]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun i a =>
    if i ∈ T.S a then Weak.bill (T.S a) (T.B a) else 0)]
  refine sum_le_sum fun a _ => ?_
  obtain ⟨i,x⟩ := T.some a
  refine (Source.base T a).trans ?_
  have b := (T.ctrl a).nn.trans (Source.base T a)
  have u := single_le_sum (s:=univ) (f:=fun j =>
    if j ∈ T.S a then Weak.bill (T.S a) (T.B a) else 0)
    (fun j _ => by split; exact b; exact le_rfl) (mem_univ i)
  simpa only [if_pos x] using u

theorem bound_mass (h : ∀ i, bill T i ≤ ε) (hq : ‖q‖ ≤ r)
    (Y : Vec ι) (hy : ‖Y‖ ≤ 2*r) :
    ‖mass (expand T hq) Y‖ ≤ Fintype.card ι * ε * ‖Y‖^2 := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (total T h) (sq_nonneg _)))
  rw [sum_mul]
  exact sum_le_sum fun a _ => (expand T hq).quad a Y (fun i =>
    (norm_le_pi_norm _ _).trans hy) _ (norm_nonneg _) (fun i _ => norm_le_pi_norm _ _)

#print axioms bound_mass

end Quantity

end YMCS.Level.PureGuard
