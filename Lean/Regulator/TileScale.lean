import TileSine
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

/-- The additive 8 pays for all finer curls. The coefficient
of b pays for the undifferentiated scalar and nonlinear errors. -/
def charge (H ε S b : ℝ) := (b*(1+32*ε)+8)*H*√S

def Controlled (H ε : ℝ) (U : Field M) (S : ℝ) :=
  ∀ {N : Shape} {b : ℕ} (A : Blur N M b) (i c : Axis),
    √b * L (tile A (i+1) (i+2) (comp (faces U) i c)) ≤ charge H ε S b

lemma bare_control (h : 2 ≤ H) (U : Field M) : Controlled H 0 U (energy U) := by
  intro N b A i c
  have t : L (comp (faces U) i c) ≤ H*√(energy U) := by
    apply le_of_sq_le_sq _ (mul_nonneg (by linarith) (sqrt_nonneg _))
    rw [mul_pow,sq_sqrt (energy_nonneg U)]
    exact (comp_sq _ _ _).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) (energy_nonneg U))
  refine (mul_le_mul_of_nonneg_left (tile_bound _ _ _ _) (sqrt_nonneg _)).trans ?_
  rw [← mul_assoc,mul_self_sqrt (Nat.cast_nonneg b)]
  refine (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg b)).trans ?_
  rw [← mul_assoc,charge]
  have hn : 0 ≤ H := by linarith
  gcongr
  linarith

lemma Controlled.out {U : Field M} (g : Controlled H ε U A) (s : flat 1 U)
    (h : 0 ≤ H) (a : 32*ε ≤ 1) :
    √(energy U) ≤ 30*H*√A := by
  have m (i c : Axis) : L (comp (faces U) i c) ≤ 10*H*√A := by
    have q := g (Blur.id M) i c
    rw [tile_unit,Nat.cast_one,sqrt_one,one_mul,charge] at q
    exact q.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) h) (sqrt_nonneg _))
  exact (sqrt_le_iff.mpr ⟨by positivity,(energy_le U s _ m).trans_eq (by ring)⟩)

lemma scale_charge {a y z Q : ℝ} (h : 0 ≤ H) (v : 0 ≤ ε)
    (m : 0 ≤ y) (k : 2 ≤ z) (w : z*Q ≤ A)
    (g : √(y*z)*a ≤ charge H ε Q (y*z)) :
    √y*a ≤ (y*(1+32*ε)+4)*H*√A := by
  have p : 0 ≤ z := by linarith
  have q := mul_le_mul_of_nonneg_right g (sqrt_nonneg z)
  rw [sqrt_mul m,charge,mul_assoc _ (√Q),mul_comm (√Q),← sqrt_mul p] at q
  have u := q.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt w) (by positivity))
  have j : √y*√z*a*√z = z*(√y*a) := by
    rw [show √y*√z*a*√z = (√z)^2*(√y*a) by ring,sq_sqrt p]
  rw [j] at u
  refine le_of_mul_le_mul_left (u.trans ?_) (by linarith : 0 < z)
  rw [← mul_assoc z,← mul_assoc z]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) h)
    (sqrt_nonneg _)

end
end YMCS.Torus.Squares
