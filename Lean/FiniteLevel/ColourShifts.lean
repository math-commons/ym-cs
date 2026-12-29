import ColourControl
/-!
# Bounds on differences of the actual signed shifts, including seam links
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open Vacuum (defect)
variable {K B : ℝ} {f : Fin 4 → ℂ}

lemma Control.times (a : Control K B f) {z : ℂ} (q : ‖z‖ ≤ 1)
    (k : 0 ≤ K) (b : 0 ≤ B) : Control K B (fun p => z * f p) :=
  (a.mul z).mono (mul_le_of_le_one_left k q) b

lemma Control.sum {I : Type} [Fintype I] {k : I → ℝ} {v : I → Fin 4 → ℂ}
    (a : ∀ i, Control (k i) B (v i)) :
    Control (∑ i, k i) B (fun p => ∑ i, v i p) := by
  constructor
  · intro p
    rw [sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (a i).each p)
  · rw [sum_comm,sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (a i).all)

lemma Control.neg (a : Control K B f) : Control K B (fun p => - f p) := by
  constructor
  · simpa using a.each
  · simpa [sum_neg_distrib] using a.all

def rotated (U : Field N) (p : Fin 4) := pulse (palette p) U

lemma shifted (U : Field N) (x y : Site N) (a : Axis) (c d : Color)
    (b : 0 ≤ B) (h : Torus.step x a = y → defect (U (x,a)) ≤ B) :
    Control 4 B (fun p => Torus.shift (rotated U p) a x y c d - Torus.shift (1:Field N) a x y c d) := by
  by_cases e : Torus.step x a = y
  · have s := (spin_control (h e) c d).times (z:=seam x a)
      (by unfold seam; split <;> simp) (by norm_num) b
    simp only [Torus.shift,if_pos e,← mul_sub]
    exact s
  · simp only [Torus.shift,if_neg e,sub_zero]
    exact Control.zero (by norm_num) b

lemma hopping (U : Field N) (i j : State N) (a : Axis) (b : 0 ≤ B)
    (h : Torus.step i.1 a = j.1 → defect (U (i.1,a)) ≤ B)
    (q : defect (U (j.1,a)) ≤ B) :
    Control 8 B (fun p => hop (rotated U p) a i j - hop (1:Field N) a i j) := by
  have u := (shifted U i.1 j.1 a i.2.1 j.2.1 b h).times
    (weight_norm a false i.2.2 j.2.2) (by norm_num) b
  have v := (shifted U j.1 i.1 a j.2.1 i.2.1 b (fun _ => q)).star.times
    (weight_norm a true i.2.2 j.2.2) (by norm_num) b
  have t := u.add v
  rw [show (4:ℝ)+4=8 by norm_num] at t
  simp only [hop,add_sub_add_comm,← mul_sub,← star_sub]
  exact t

end LocalDet

#print axioms LocalDet.Control.times
#print axioms LocalDet.Control.sum
#print axioms LocalDet.Control.neg
#print axioms LocalDet.shifted
#print axioms LocalDet.hopping

end FiveBox
end YMCS.Marked.FiniteLevel
