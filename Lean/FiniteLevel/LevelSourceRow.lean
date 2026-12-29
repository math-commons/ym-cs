import LevelSourceBasis
import LevelSourceExpand
/-!
# The support-weighted row controls every dual coordinate
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Source
open YMCS.Torus YMCS.Torus.Vacuum
open Station Schwarz
variable {ι α : Type} [Fintype ι] {r C η : ℝ}
variable (T : Input ι α r) {q p : Vec ι}
variable [Fintype α] {ε : ℝ}
def bill (i : ι) := ∑ a, if i ∈ T.S a then Weak.bill (T.S a) (T.B a) else 0

omit [Fintype α] in
lemma base (a : α) : T.B a ≤ Weak.bill (T.S a) (T.B a) := by
  have n := (T.ctrl a).nn
  have c : 1 ≤ ((T.S a).card : ℝ) := by exact_mod_cast (T.some a).card_pos
  apply le_trans (le_mul_of_one_le_left n (show 1 ≤ (4:ℝ)^(T.S a).card from
    one_le_pow₀ (by norm_num)))
  exact le_mul_of_one_le_left (by positivity) (by nlinarith)

def collect (G : α → Vec ι →L[ℂ] ℂ) : Vec ι →L[ℂ] ℂ :=
  ∑ a, (G a).comp (mask (T.S a))

theorem row (h : ∀ e, bill T e ≤ ε)
    {G : α → Vec ι →L[ℂ] ℂ} {b : ℝ} (hn : 0 ≤ ε) (hb : 0 ≤ b)
    (g : ∀ a, ‖G a‖ ≤ 2*T.B a*b) : ‖dual (collect T G)‖ ≤ 2*ε*b := by
  have pos : 0 ≤ 2*ε*b := by positivity
  refine (pi_norm_le_iff_of_nonneg pos).mpr fun i =>
    (pi_norm_le_iff_of_nonneg pos).mpr fun j => ?_
  simp only [dual,collect,_root_.sum_apply,ContinuousLinearMap.comp_apply]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h i) zero_le_two) hb)
  rw [bill,mul_sum,sum_mul]
  apply sum_le_sum
  intro a _
  split
  · have c : ‖mask (T.S a) (axis i j)‖ ≤ 1 :=
      bounded zero_le_one fun k _ => (norm_le_pi_norm _ _).trans (unit i j)
    have bnd := ((G a).le_opNorm (mask (T.S a) (axis i j))).trans
      (mul_le_of_le_one_right (norm_nonneg _) c)
    exact bnd.trans ((g a).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (base T a) zero_le_two) hb))
  · next no => simp [away j no]

#print axioms row

end Source

end YMCS.Level.PureGuard
