import StripDeficit
set_option autoImplicit false
open Real Finset Filter
namespace YMCS.StripPrice
noncomputable section

variable {I J : Type} {z : I → ℝ} {p q r s a b x y n : ℝ}
variable (T : ThermalGrid n)

theorem ThermalGrid.upper (hs : 2 ≤ s) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (u : T.allowed s) (v : T.allowed a) (w : T.allowed b) :
    T.d s a b ≤ g s * (g a * g b * n) := by
  have c : T.d 2 2 2 ≤ n/8 := by unfold ThermalGrid.d; linarith only [T.heat]
  have x := stretch hb c (T.sec le_rfl hb le_rfl le_rfl T.two w T.two T.two)
  have y : T.d 2 2 b = T.d b 2 2 := by
    unfold ThermalGrid.d
    rw [T.cycle _ _ _ T.two T.two w]
  rw [← y] at x
  have m := stretch ha x (T.sec le_rfl ha le_rfl hb T.two v T.two w)
  have t : T.d 2 a b = T.d a 2 b := by
    unfold ThermalGrid.d
    rw [T.swap _ _ _ T.two v w]
  rw [← t] at m
  exact (stretch hs m (T.sec le_rfl hs ha hb T.two u v w)).trans_eq (by ring)

theorem ThermalGrid.finish (hs : 2 ≤ s) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (u : T.allowed s) (v : T.allowed a) (w : T.allowed b) :
    T.pressure 2 2 2 - T.pressure s a b ≤ g s*n - n/8 := by
  have k := T.upper hs ha hb u v w
  have i := mul_le_of_le_one_left T.nn
    ((mul_le_of_le_one_right (nonneg ha) (at_most hb)).trans (at_most ha))
  have j := k.trans (mul_le_mul_of_nonneg_left i (nonneg hs))
  unfold ThermalGrid.d at j
  linarith only [j,T.heat]

end
end YMCS.StripPrice
