import GreenBands
import Mathlib.Algebra.Polynomial.Eval.Degree
/-!
# Polynomial degree gives a genuine support bound on the periodic lattice
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson.Differences (extent extent_cost extent_zero)
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

def rad (x : Point m) := sep 0 x

lemma sep_sub (x y : Point m) : sep x y = rad (x-y) := by
  rw [rad,Spatial.symm x y,← Spatial.radius_eq,← Spatial.radius_eq]
  simp [Spatial.radius,YMCS.Ward.Path.offset]

lemma sep_translate (x y z : Point m) : sep (x+z) (y+z) = sep x y := by
  rw [sep_sub,add_sub_add_right_eq_sub,← sep_sub]

lemma rad_pos (x : Point m) : 0 ≤ rad x := Spatial.nonneg _ _
lemma rad_zero (m : ℕ+) : rad (0 : Point m) = 0 := dist_self _

lemma shift_one (x : Point m) (p : Move) : sep x (x + shift m p) ≤ 1 := by
  unfold shift
  split
  · rw [← sub_eq_add_neg]
    exact back_one x p.1 true
  · rw [Spatial.symm]
    exact (YMCS.Ward.Path.actualGrid _).hop x p.1

lemma shift_lower (x : Point m) (p : Move) : rad x ≤ rad (x+shift m p) + 1 :=
  (Spatial.tri 0 _ x).trans (add_le_add le_rfl (by rw [Spatial.symm]; exact shift_one x p))

lemma laplace_synthesis (b : Mode m → ℂ) (x : Point m) :
    laplace (synthesis b) x = synthesis (fun r => b r * (stiffness r:ℂ)) x := by
  unfold synthesis
  rw [laplace_div,laplace_sum (fun r z => b r * charOf r z)]
  refine congrArg (· / (m:ℂ)^3) (sum_congr rfl fun r _ => ?_)
  rw [mul_assoc,← laplace_char,laplace,laplace,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma monomial_support (i : ℕ) (x : Point m) (h : (i:ℝ) < rad x) :
    synthesis (fun r => (stiffness r:ℂ)^i) x = 0 := by
  induction i generalizing x with
  | zero =>
    have ne : x ≠ 0 := by intro e; rw [e,rad_zero] at h; norm_num at h
    simp [synthesis,all_tones,ne]
  | succ i ih =>
    rw [Nat.cast_succ] at h
    simp only [pow_succ,← laplace_synthesis (fun r => (stiffness r:ℂ)^i)]
    rw [laplace]
    refine sum_eq_zero fun a _ => ?_
    have z (p : Move) := ih (x + shift m p) (by linarith [shift_lower x p])
    have u := z (a,false)
    have v := z (a,true)
    simp only [shift,Bool.false_eq_true,ite_false,ite_true,← sub_eq_add_neg] at u v
    rw [ih x (by linarith),u,v]
    ring

theorem polynomial_support (P : Polynomial ℝ) (x : Point m) (h : (P.natDegree:ℝ) < rad x) :
    synthesis (fun r => ((P.eval (stiffness r / 12) / 144:ℝ):ℂ)) x = 0 := by
  unfold synthesis
  apply div_eq_zero_iff.mpr
  left
  simp only [Polynomial.eval_eq_sum_range,Finset.sum_div,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  have l : (i:ℝ) ≤ P.natDegree := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  have z := monomial_support i x (l.trans_lt h)
  unfold synthesis at z
  have p : (m:ℂ) ≠ 0 := by exact_mod_cast m.property.ne'
  have a := (div_eq_zero_iff.mp z).resolve_right (pow_ne_zero _ p)
  have e (r : Mode m) :
      ((↑(P.coeff i * (stiffness r / 12)^i / 144) : ℂ) * charOf r x) =
      ((P.coeff i:ℂ) / 12^i / 144) * ((stiffness r:ℂ)^i * charOf r x) := by
    push_cast
    rw [div_pow]
    ring
  simp only [e,← mul_sum,a,mul_zero]

lemma delta_support (f : Point m → ℂ) (r : ℝ) (h : ∀ x, r < rad x → f x = 0)
    (w : List Move) (x : Point m) (a : r + w.length < rad x) : delta w f x = 0 := by
  induction w generalizing x with
  | nil => exact h x (by simpa using a)
  | cons p w ih =>
    rw [List.length_cons,Nat.cast_succ] at a
    rw [delta,ih x (by linarith),ih _ (by linarith [shift_lower x p]),sub_zero]

theorem band_support (w : List Move) (hw : w.length ≤ 4) (j : ℕ) (x : Point m)
    (h : 20 * (2:ℝ)^j < rad x) :
    delta w (synthesis (fun r => (band j r:ℂ))) x = 0 := by
  refine delta_support _ _ (fun y => polynomial_support (Shell.piece j) y) _ _ ?_
  have a : ((Shell.piece j).natDegree:ℝ) ≤ 16 * (2:ℝ)^j := by
    exact_mod_cast Shell.finite_range j
  have b : (w.length:ℝ) ≤ 4 := by exact_mod_cast hw
  linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)]

#print axioms polynomial_support
#print axioms band_support

end YMCS.Torus.ParityClover.Grid.Cube
end
