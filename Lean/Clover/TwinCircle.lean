import TwinArc
/-!
# Multiplication, powers and cost along the quaternion circle
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
open YMCS.Torus
open YMCS.Level.PureGuard.Probe.Replica
variable {N : Shape} {k : ℤ} {β : ℝ} {n : ℕ}

open Vacuum Cells
variable {M L : Shape} {l : ℕ+} {T : Field M → Field N}

namespace Signal
open Comparison Slice Axes
open YMCS.Level.PureGuard
open YMCS.Torus.WilsonLoop.Time.Step

variable {I : Laws M} {n : ℕ} {V W : Field N} {J : Laws (Cells.fine l M)}

open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Marked.FiniteLevel.Depth
variable {j m : ℕ} {S : ℝ}

namespace Arc
open Matrix
variable {a b c t u : ℝ}

lemma add (p : Direction) (t u : ℝ) : circle p (t+u) = circle p t * circle p u := by
  have a : (circle p t * circle p u).val = mat p t * mat p u := rfl
  apply unique <;> rw [a] <;> apply Complex.ext <;>
    simp [circle,mat,Matrix.mul_apply,Color,Fin.sum_univ_two,
      Real.cos_add,Real.sin_add,Complex.mul_re,Complex.mul_im] <;>
    linarith only [congrArg (· * (sin t * sin u)) p.unit]

lemma pow (p : Direction) (t : ℝ) (n : ℕ) :
    circle p t ^ n = circle p (n*t) := by
  induction n with
  | zero => simp [zero]
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,add_mul,one_mul,add]

lemma price (p : Direction) (t : ℝ) : defect (circle p t) ≤ t^2/2 := by
  rw [defect,trace_fin_two,(quaternion _).1,Complex.add_re,Complex.conj_re]
  change 1-(cos t + cos t)/2 ≤ _
  have e := Real.cos_two_mul (t/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at e
  have r := pow_le_pow_left₀ (abs_nonneg _) (show |sin (t/2)| ≤ |t/2| from Real.abs_sin_le_abs) 2
  rw [sq_abs,sq_abs] at r
  nlinarith only [e,r,Real.sin_sq_add_cos_sq (t/2)]

#print axioms pow
#print axioms price

end Arc

end Signal

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Paired
