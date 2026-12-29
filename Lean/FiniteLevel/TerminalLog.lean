import TerminalOrders
/-!
# A real log-modulus derivative with no branch choice
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal

open Real Set

variable {u v : ℝ → ℂ} {s : ℝ} {z : ℂ}

theorem log_deriv (h : HasDerivAt u z s) (k : u s ≠ 0) :
    HasDerivAt (fun x => log ‖u x‖) (z / u s).re s := by
  have W := (h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr k))).const_mul (1/2)
  have e : (fun x => (1/2 : ℝ) * log (‖u x‖^2)) = fun x => log ‖u x‖ := by
    ext x
    rw [log_pow]
    push_cast
    ring
  rw [e] at W
  suffices (z / u s).re = (1/2:ℝ) * (2 * inner ℝ (u s) z / ‖u s‖^2) from this.symm ▸ W
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  change _ = (1/2:ℝ) * (2 * (z * conj (u s)).re / ‖u s‖^2)
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

variable {a b : ℝ → ℂ} {V B : ℝ}

def logDiff (u v : ℝ → ℂ) (V x : ℝ) := log ‖u x‖ - V * log ‖v x‖

theorem log_interval
    (hu : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt u (a x) x)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt v (b x) x)
    (ku : ∀ x ∈ Icc (0:ℝ) 1, u x ≠ 0)
    (kv : ∀ x ∈ Icc (0:ℝ) 1, v x ≠ 0)
    (bd : ∀ x ∈ Icc (0:ℝ) 1, ‖a x/u x - V * (b x/v x)‖ ≤ B) :
    |logDiff u v V 1 - logDiff u v V 0| ≤ B := by
  have h (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
      HasDerivAt (logDiff u v V) ((a x/u x - V * (b x/v x)).re) x := by
    simp [Complex.mul_re]
    exact
      (log_deriv (hu x hx) (ku x hx)).sub ((log_deriv (hv x hx) (kv x hx)).const_mul V)
  have d := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x hx => (h x hx).hasDerivWithinAt)
    (fun x hx => (Real.norm_eq_abs _).trans_le ((Complex.abs_re_le_norm _).trans (bd x hx)))
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa using d

#print axioms log_deriv
#print axioms log_interval

end YMCS.Terminal
