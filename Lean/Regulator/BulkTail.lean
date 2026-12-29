import PeriodThree
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section
variable {n x y z a b s t δ : ℝ}
variable (T : ThermalGrid n)

lemma ThermalGrid.gap (h : 2 ≤ x) (i : x ≤ y)
    (ha : 2 ≤ a) (hb : 2 ≤ b)
    (l : T.allowed x) (u : T.allowed y) (v : T.allowed a) (f : T.allowed b) :
    0 ≤ T.pressure x a b - T.pressure y a b ∧
    T.pressure x a b - T.pressure y a b ≤ (2/x)*n := by
  have p : 0 < y := by linarith
  have d : 0 < y*(x-1) := mul_pos p (by linarith)
  have h₁ : T.d x a b ≤ n := by
    have g := (T.finish h ha hb l v f).trans
      (sub_le_sub (mul_le_of_le_one_left T.nn (at_most h)) le_rfl)
    unfold ThermalGrid.d
    linarith only [g,T.heat]
  have h₂ : (y-x)/(y*(x-1)) ≤ 2/x := by
    rw [div_le_div_iff₀ d (by linarith)]
    nlinarith only [sq_nonneg x,mul_le_mul_of_nonneg_left h p.le]
  refine ⟨sub_nonneg.mpr (T.mono (by linarith) i (by linarith) (by linarith) l u v f),?_⟩
  have z := T.sec h i ha hb l u v f
  rw [ThermalGrid.d,ThermalGrid.d,sub_sub_sub_cancel_left] at z
  exact z.trans ((mul_le_mul_of_nonneg_left h₁ (div_nonneg (sub_nonneg.mpr i) d.le)).trans
    (mul_le_mul_of_nonneg_right h₂ T.nn))

end
end YMCS.StripPrice
