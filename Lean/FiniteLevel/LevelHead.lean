import LevelCellRead
/-!
# The coefficient left by the regular chart and the two small pieces
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Level

open Filter Real YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open scoped Topology
variable {k m j : ℕ} {A δ : ℝ}


open YMCS.Marked.FiniteLevel.Depth

def multiplier (k : ℕ) :=
  (1/(4*π)) * ((k:ℝ)/(2*π)) * (1/π) * (2*π)^3

lemma multiplier_eq (k : ℕ) : multiplier k = k := by
  unfold multiplier
  field_simp
  ring

variable {G : Logs} {a : ℂ} {s : Shape3}

structure Head (G : Logs) (k : ℕ) (a : ℂ) (s : Shape3) where
  reg : ℂ
  pin : ℂ
  rest : ℂ
  leading : ‖reg - multiplier k‖ ≤ k/64
  central : ‖pin‖ ≤ k/64
  tail : ‖rest‖ ≤ k/64
  total : G s = log ‖Complex.exp ((vol s:ℂ)*a) * (reg + pin + rest)‖

variable (p : Head G k a s)

theorem Head.unit :
    ‖p.reg + p.pin + p.rest - (k:ℂ)‖ ≤ (k:ℝ)/16 := by
  have h := p.leading
  rw [multiplier_eq,Complex.ofReal_natCast] at h
  rw [show p.reg + p.pin + p.rest - k = (p.reg-k) + p.pin + p.rest by ring]
  apply (norm_add_le _ _).trans
  linarith only [norm_add_le (p.reg-k) p.pin,h,p.central,p.tail,Nat.cast_nonneg (α:=ℝ) k]

theorem Head.size :
    (k:ℝ)/2 ≤ ‖p.reg + p.pin + p.rest‖ := by
  have x := (abs_norm_sub_norm_le _ _).trans p.unit
  rw [Complex.norm_natCast] at x
  linarith only [(abs_le.mp x).1,Nat.cast_nonneg (α:=ℝ) k]

include p in
theorem Head.offset (hk : 0 < k) :
    |G s - (vol s * a.re + log (k:ℝ))| ≤ 1/8 := by
  let w := p.reg + p.pin + p.rest
  have v : 0 < (k:ℝ) := by exact_mod_cast hk
  have z : (k:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have x : ‖w/k - 1‖ ≤ 1/16 := by
    rw [div_sub_one z,norm_div,Complex.norm_natCast,div_le_iff₀ v]
    exact p.unit.trans_eq (by ring)
  have d := log_ratio z (by norm_num : (1:ℝ)/16 ≤ 1/2) x
  rw [Complex.norm_natCast] at d
  have nz : 0 < ‖w‖ := (half_pos v).trans_le p.size
  rw [p.total,norm_mul,Complex.norm_exp,Real.log_mul (exp_pos _).ne' nz.ne',
    Real.log_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    add_sub_add_left_eq_sub]
  exact d.trans_eq (by norm_num)

#print axioms multiplier_eq
#print axioms Head.unit
#print axioms Head.size
#print axioms Head.offset

end YMCS.Level
