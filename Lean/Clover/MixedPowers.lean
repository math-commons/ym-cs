import MixedEnvelope
/-!
# Separate the radius charged on a light vertex from the physical cutoff

The classical degree is p+2. A light vertex has degree p. Using the
two spare powers, its coefficient is discounted even if the cutoff
divided by the fluctuation scale tends to infinity.
-/
set_option autoImplicit false
namespace YMCS.Mixed
noncomputable section
open Vertices

def discount (κ : ℝ) (p d : ℕ) : ℝ := if d = p then κ else 1

variable {a b κ q z : ℝ} {p d j : ℕ}

theorem tagged_power (extra : d = p ∨ d = p+2) (hj : 1 ≤ j) (hp : j ≤ p)
    (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hk : 0 ≤ κ) (le : κ ≤ 1)
    (small : a*q ≤ 1) (rate : a ≤ κ*b) :
    a^p*q^d ≤ discount κ p d * ((b*q)^j*q^2) := by
  have q0 := zero_le_one.trans hq
  have hi := Majorant.scaled hq ha small (by omega : d ≤ p+2) hp
  have mid := pow_le_pow_left₀ (mul_nonneg ha q0) (mul_le_mul_of_nonneg_right rate q0) j
  rw [mul_assoc,mul_pow κ] at mid
  refine hi.trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mid.trans ?_) (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h := pow_le_pow_of_le_one hk le hj
  rw [pow_one] at h
  unfold discount
  split
  · exact h
  exact h.trans le

theorem capped_power (extra : d = p ∨ d = p+2) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (small : a*q ≤ z) (top : z ≤ 1)
    (low : a ≤ κ*z) :
    a^p*q^d ≤ discount κ p d * (z*q^2) := by
  have q0 := zero_le_one.trans hq
  have h := small.trans top
  rcases extra with rfl|rfl
  · rw [discount,if_pos rfl,← mul_pow,← mul_assoc]
    refine (pow_le_pow_of_le_one (mul_nonneg ha q0) h hp).trans ?_
    rw [pow_one]
    exact mul_le_mul low (by simpa using pow_le_pow_right₀ hq (by decide : 1 ≤ 2))
      q0 (ha.trans low)
  · have m := Majorant.scaled hq ha h (le_refl (p+2)) hp
    rw [pow_one] at m
    rw [discount,if_neg (by omega),one_mul]
    exact m.trans (mul_le_mul_of_nonneg_right small (sq_nonneg _))

variable (P : Parameters)

def unitPrice := 1 / (1048576 * P.C)
def tailPrice := 1 / (4 * P.C)
def light := 1048576 * P.C * P.u / P.r

theorem unit_pos : 0 < unitPrice P := by
  have hc := zero_lt_one.trans_le P.hc
  unfold unitPrice
  positivity

theorem unit_le : unitPrice P ≤ tailPrice P := by
  have hc := zero_lt_one.trans_le P.hc
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem tail_le : tailPrice P ≤ 1 := by
  have hc := P.hc
  exact (div_le_iff₀ (by linarith : 0 < 4*P.C)).mpr (by linarith)

theorem light_pos : 0 < light P := by
  have hc := zero_lt_one.trans_le P.hc
  have hr := P.rp
  have hu := P.tp.trans_le P.tu
  unfold light
  positivity

theorem light_le : light P ≤ 1 := by
  unfold light
  have h := (div_le_iff₀ P.rp).mp P.tiny
  exact (div_le_iff₀ P.rp).mpr (by linarith)

theorem match_gain : P.t / P.r = light P * (P.t / P.u * unitPrice P) := by
  have hc := zero_lt_one.trans_le P.hc
  have hr := P.rp
  have hu := P.tp.trans_le P.tu
  unfold light unitPrice
  field_simp

theorem gain_le : P.t / P.u * unitPrice P ≤ tailPrice P :=
  (mul_le_of_le_one_left (unit_pos P).le
    ((div_le_one (P.tp.trans_le P.tu)).mpr P.tu)).trans (unit_le P)

theorem clip_le {q : ℝ} (cap : q ≤ P.δ / P.t) : P.t / P.r * q ≤ tailPrice P := by
  have ht := P.tp
  have hr := P.rp
  have hc := zero_lt_one.trans_le P.hc
  refine (mul_le_mul_of_nonneg_left cap (by positivity : 0 ≤ P.t / P.r)).trans ?_
  rw [show P.t / P.r * (P.δ / P.t) = P.δ / P.r by field_simp]
  have h := (div_le_iff₀ hr).mp P.ball
  exact (div_le_div_iff₀ hr (by positivity : 0 < 4*P.C)).mpr (by linarith)

#print axioms tagged_power
#print axioms capped_power
#print axioms match_gain
end
end YMCS.Mixed
