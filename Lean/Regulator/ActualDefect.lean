import PhysicalLogarithm
import PhysicalHistory
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+} {s : ℝ}

namespace Laws

def loss (Y : Laws M) (V : Field M) :=
  Real.log ‖Y.a V‖ - (Real.log (Y.e V) + Real.log (Y.p V))/2

def live (Y : Laws M) (V : Field M) := Y.a V ≠ 0 ∧ 0 < Y.e V ∧ 0 < Y.p V

theorem alive {Y : Laws M} (h : Y.good) {V : Field M} (k : Y.a V ≠ 0) :
    Y.live V := by
  have p := (sq_pos_of_pos (norm_pos_iff.mpr k)).trans_le (h V).bound
  exact ⟨k,pos_of_mul_pos_left p (h V).right,pos_of_mul_pos_right p (h V).left⟩

lemma log_loss {Y : Laws M} {V : Field M} (h : Y.live V) :
    2*Y.loss V = Real.log (‖Y.a V‖^2) - Real.log (Y.e V * Y.p V) := by
  rw [loss,Real.log_pow,Real.log_mul h.2.1.ne' h.2.2.ne']
  ring

theorem sign {Y : Laws M} (h : Y.good) {V : Field M} (j : Y.live V) :
    Y.loss V ≤ 0 := by
  have g := Real.log_le_log (sq_pos_of_pos (norm_pos_iff.mpr j.1)) (h V).bound
  linarith only [log_loss j,g]

theorem zero_loss (β : ℝ) (k : ℤ) {V : Field M} (h : (start M β k).live V) :
    (start M β k).loss V = 0 := by
  have z := log_loss h
  have e : ‖(start M β k).a V‖^2 = (start M β k).e V * (start M β k).p V :=
    Torus.bare β k V
  rw [e,sub_self] at z
  linarith

def real_log (Y : Laws M) (V : Field M) :=
  Real.log ‖Y.a V‖ -
    (Real.log ‖(Y.e V:ℂ)‖ + Real.log ‖(Y.p V:ℂ)‖)/2

theorem real_log_eq {Y : Laws M} (h : Y.good) (V : Field M) :
    Y.real_log V = Y.loss V := by
  rw [real_log,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg (h V).left,
    Real.norm_of_nonneg (h V).right,loss]

end Laws

def gap (a e p : ℝ) := a - (e+p)/2
def logGap (a e p : ℂ) := gap (Real.log ‖a‖) (Real.log ‖e‖) (Real.log ‖p‖)

lemma strip_scalar {c : ℝ} (hc : 0 < c) {a e p x y z : ℂ}
    (a₀ : a ≠ 0) (e₀ : e ≠ 0) (p₀ : p ≠ 0) (dx : x ≠ 0) (dy : y ≠ 0) (dz : z ≠ 0) :
    logGap (c*a*x) (c*e*y) (c*p*z) - logGap a e p = logGap x y z := by
  have h (v u : ℂ) (b : v ≠ 0) (d : u ≠ 0) :
      Real.log ‖c*v*u‖ = Real.log c + Real.log ‖v‖ + Real.log ‖u‖ := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hc.le,
      Real.log_mul (mul_ne_zero hc.ne' (norm_ne_zero_iff.mpr b)) (norm_ne_zero_iff.mpr d),
      Real.log_mul hc.ne' (norm_ne_zero_iff.mpr b)]
  rw [logGap,logGap,logGap,h a x a₀ dx,h e y e₀ dy,h p z p₀ dz,gap,gap,gap]
  ring

end
end YMCS.Torus.Vacuum.Comparison
