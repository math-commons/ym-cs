import Detour
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Smoothing the stationary tree representative

K is the Hessian in the free tree coordinates multiplied by the noise
variance. D includes that variance, so the output Hessian has the form
D d divided by the same variance. I and P are straight and predicted
transport. The homotopy operators already include the embedding of
the free links in the full fine grid where needed.
-/

namespace YMCS.CornerLift
noncomputable section

variable {C F T X Y : Type*} [AddCommGroup C] [AddCommGroup F]

/-- Multiply the two matrix equations by τ before eliminating K.
No division by the coarse Hessian is involved. -/
theorem schur (K : T → T) (P : T → C) (P' : C → T) (S : C → T)
    (S' : T → C) (H : C → C) (a : C) (hs : K (S a) = P' a)
    (hv : H a = S' (K (S a)) - S' (P' a) - P (S a) + a) :
    P (S a) = a - H a := by
  rw [hv,hs]
  abel

def correction (W : C →+ F) (L : Y → C) (H : Y → F)
    (R : X → Y) (D : X → C) (x : X) :=
  H (R x) - W (L (R x)) - W (D x)

theorem factor (W : C →+ F) (L : Y → C) (H : Y → F)
    (R : X → Y) (D : X → C) (d : C → X) (curl : T → Y)
    (P I : T → C) (raw : T) (v grad : F) (a : C)
    (hs : P raw = a - D (d a))
    (hp : P raw - I raw = L (curl raw))
    (hf : curl raw = R (d a))
    (hh : v - W (I raw) = grad + H (curl raw)) :
    v - grad = W a + correction W L H R D (d a) := by
  have eq : I raw = a - D (d a) - L (R (d a)) := by
    rw [hs,hf] at hp
    rw [← hp]
    abel
  rw [eq,hf,map_sub,map_sub] at hh
  rw [sub_eq_iff_eq_add.mp hh, correction]
  abel

section
variable {A B E G : Type*} [NormedAddCommGroup A] [NormedAddCommGroup B]
  [NormedAddCommGroup E] [NormedAddCommGroup G]

theorem size (W : A →+ B) (L : G → A) (H : G → B)
    (R : E → G) (D : E → A) {l w h r m k : ℝ}
    (hl : 0 < l) (hw : 0 ≤ w) (hh : 0 ≤ h) (hm : 0 ≤ m)
    (hW : ∀ a, ‖W a‖ ≤ w/l * ‖a‖)
    (hL : ∀ y, ‖L y‖ ≤ m*l^2 * ‖y‖)
    (hH : ∀ y, ‖H y‖ ≤ h*l * ‖y‖)
    (x : E) (hR : ‖R x‖ ≤ r/l^2 * ‖x‖) (hD : ‖D x‖ ≤ k * ‖x‖) :
    ‖correction W L H R D x‖ ≤ ((h+w*m)*r+w*k)/l * ‖x‖ := by
  unfold correction
  apply (norm_sub_le _ _).trans
  have hu := (hH (R x)).trans (mul_le_mul_of_nonneg_left hR (by positivity))
  have hv := (hL (R x)).trans (mul_le_mul_of_nonneg_left hR (by positivity))
  have hz := (hW _).trans (mul_le_mul_of_nonneg_left hv (by positivity))
  have hd := (hW _).trans (mul_le_mul_of_nonneg_left hD (by positivity))
  apply (add_le_add ((norm_sub_le _ _).trans (add_le_add hu hz)) hd).trans
  apply le_of_eq
  field_simp

end

end
end YMCS.CornerLift
