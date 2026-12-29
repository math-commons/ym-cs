import StripThermal
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}
variable (T : ThermalGrid n)

def ThermalGrid.d (s a b : ℝ) := T.pressure 1 2 2 - T.pressure s a b

theorem ThermalGrid.mono (h : 0 < q) (k : q ≤ s) (ha : 0 < a) (hb : 0 < b)
    (l : T.allowed q) (u : T.allowed s) (v : T.allowed a) (w : T.allowed b) :
    T.pressure s a b ≤ T.pressure q a b :=
  le_of_mul_le_mul_left ((T.spectrum s a b u v w).le (h.trans_le k)
    ((T.spectrum q a b l v w).unit.raise h k)) (mul_pos ha hb)

include T in
theorem ThermalGrid.nn : 0 ≤ n := by
  have m := T.mono (by norm_num : (0:ℝ)<1) (by norm_num) (by norm_num)
    (by norm_num) T.one T.two T.two T.two
  linarith only [T.heat,m]

theorem ThermalGrid.short (ha : 2 ≤ a) (hb : 2 ≤ b)
    (v : T.allowed a) (w : T.allowed b) :
    T.pressure 1 a b ≤ T.pressure 1 2 2 := by
  calc
    _ = T.pressure a 1 b := T.swap _ _ _ T.one v w
    _ ≤ T.pressure 2 1 b := T.mono (by norm_num) ha (by norm_num) (by linarith)
      T.two v T.one w
    _ = T.pressure 1 2 b := T.swap _ _ _ T.two T.one w
    _ = T.pressure b 1 2 := T.cycle _ _ _ T.one T.two w
    _ ≤ T.pressure 2 1 2 := T.mono (by norm_num) hb (by norm_num) (by norm_num)
      T.two w T.one T.two
    _ = _ := T.swap _ _ _ T.two T.one T.two

theorem ThermalGrid.sec (h : 2 ≤ q) (k : q ≤ s) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (l : T.allowed q) (u : T.allowed s) (v : T.allowed a) (w : T.allowed b) :
    T.d s a b - T.d q a b ≤ (s-q)/(s*(q-1)) * T.d q a b := by
  have j := (T.spectrum 1 a b T.one v w).secant (T.spectrum _ _ _ u v w)
    (T.spectrum _ _ _ l v w) h k
  unfold ThermalGrid.d
  rw [sub_sub_sub_cancel_left]
  apply secant h k (T.short ha hb v w)
  apply le_of_mul_le_mul_left _ (mul_pos (by linarith : 0 < a) (by linarith : 0 < b))
  linarith only [j]

end
end YMCS.StripPrice
