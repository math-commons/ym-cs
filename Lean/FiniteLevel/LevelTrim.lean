import LevelCount
/-!
# Removing the leading factor before paying the terminal absolute mass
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
open YMCS.Torus

variable {s : Shape3} {G : Logs} {a c : ℂ} {B : Schedule} {y C : ℝ}

theorem genuine_ne (B : Schedule) (k j : ℕ) (s : Shape3) :
    genuine B k j s ≠ 0 := by
  have p : 0 ≤ beta 1 (B.spacing j) := by
    unfold beta
    have := B.spacing_pos j
    positivity
  have h := (strict_trace (B.mesh j s).sides p k).2
  intro q
  change 0 < (genuine B k j s).re at h
  rw [q,Complex.zero_re] at h
  exact lt_irrefl _ h

theorem origin {z : ℂ} (f : genuine B k j s = c * z) :
    c ≠ 0 ∧ B.logs k j s = log ‖c‖ + log ‖z‖ := by
  have g := genuine_ne B k j s
  rw [f] at g
  have h := mul_ne_zero_iff.mp g
  refine ⟨h.1,?_⟩
  rw [logs,f,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr h.1) (norm_ne_zero_iff.mpr h.2)]

theorem return_size (i : 2 ≤ k) (p : Head G k a s) :
    exp (vol s * a.re) ≤ exp (G s) := by
  rw [p.total,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  have f : 2 ≤ (k:ℝ) := by exact_mod_cast i
  have h : 1 ≤ ‖p.reg + p.pin + p.rest‖ := by linarith only [p.size,f]
  rw [Real.exp_log (mul_pos (exp_pos _) (zero_lt_one.trans_le h))]
  exact le_mul_of_one_le_right (exp_pos _).le h

theorem returned {z : ℂ} (i : 2 ≤ k) (p : Head G k a s) (nc : c ≠ 0)
    (w : c * z = Complex.exp ((vol s:ℂ)*a) * (p.reg + p.pin + p.rest)) :
    z ≠ 0 ∧ G s = log ‖c‖ + log ‖z‖ := by
  have f : 2 ≤ (k:ℝ) := by exact_mod_cast i
  have h : 0 < ‖p.reg + p.pin + p.rest‖ := by linarith only [p.size,f]
  have e := mul_ne_zero (Complex.exp_ne_zero ((vol s:ℂ)*a)) (norm_pos_iff.mp h)
  rw [← w] at e
  have d := (mul_ne_zero_iff.mp e).2
  exact ⟨d,by rw [p.total,← w,norm_mul,Real.log_mul
    (norm_ne_zero_iff.mpr nc) (norm_ne_zero_iff.mpr d)]⟩

theorem absorb {z : ℂ} {T : ℝ} (i : 2 ≤ k) (p : Head G k a s) (nc : c ≠ 0)
    (nz : z ≠ 0) (e : G s = log ‖c‖ + log ‖z‖)
    (h : ‖c‖ * T ≤ exp (2*C*y + vol s * a.re)) :
    T ≤ exp (2*C*y) * ‖z‖ := by
  have r := return_size i p
  rw [e,exp_add,exp_log (norm_pos_iff.mpr nc),exp_log (norm_pos_iff.mpr nz)] at r
  rw [exp_add] at h
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr nc)
  rw [mul_left_comm]
  exact h.trans (mul_le_mul_of_nonneg_left r (exp_pos _).le)

#print axioms genuine_ne
#print axioms origin
#print axioms return_size
#print axioms returned
#print axioms absorb

end YMCS.Level
