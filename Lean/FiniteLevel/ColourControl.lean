import FourColours
/-!
# Simultaneous control of the four rotated errors and their sum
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

structure Control (K B : ℝ) (f : Fin 4 → ℂ) : Prop where
  each : ∀ p, ‖f p‖ ≤ K * √B
  all : ‖∑ p, f p‖ ≤ K * B

variable {K L B : ℝ} {f q : Fin 4 → ℂ}

lemma Control.mono (a : Control K B f) (b : K ≤ L) (c : 0 ≤ B) : Control L B f :=
  ⟨fun p => (a.each p).trans (mul_le_mul_of_nonneg_right b (Real.sqrt_nonneg _)),
    a.all.trans (mul_le_mul_of_nonneg_right b c)⟩

lemma Control.add (a : Control K B f) (b : Control L B q) :
    Control (K+L) B (fun p => f p + q p) := by
  constructor
  · intro p
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (a.each p) (b.each p))
  · rw [sum_add_distrib,add_mul]
    exact (norm_add_le _ _).trans (add_le_add a.all b.all)

lemma Control.mul (a : Control K B f) (z : ℂ) :
    Control (‖z‖*K) B (fun p => z * f p) := by
  constructor
  · intro p
    rw [norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (a.each p) (norm_nonneg _)
  · rw [← mul_sum,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left a.all (norm_nonneg _)

lemma Control.star (a : Control K B f) : Control K B (fun p => star (f p)) := by
  constructor
  · simpa using a.each
  · rw [← star_sum,norm_star]; exact a.all

lemma Control.zero (k : 0 ≤ K) (b : 0 ≤ B) : Control K B (fun _ => 0) := by
  constructor <;> simp <;> positivity

lemma de_nonneg (g : SU) : 0 ≤ defect g := by
  unfold defect
  linarith [trace_le g]

theorem spin_control {g : SU} (h : defect g ≤ B) (c d : Color) :
    Control 4 B (fun p => ((spinUp (palette p) g).val - 1) c d) := by
  have b := (de_nonneg g).trans h
  constructor
  · intro p
    refine (SpectralRows.entryBound _ c d).trans ?_
    apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (by positivity)
    rw [mul_pow,Real.sq_sqrt b,wilson_norm]
    change 2 * defect _ ≤ _
    rw [spin_defect]
    linarith
  · rw [← Matrix.sum_apply,spin_sum]
    refine (SpectralRows.entryBound _ c d).trans ?_
    rw [norm_smul,norm_one,mul_one,norm_mul,norm_neg,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (de_nonneg g)]
    norm_num
    linarith

end LocalDet

#print axioms LocalDet.Control.mono
#print axioms LocalDet.Control.add
#print axioms LocalDet.Control.mul
#print axioms LocalDet.Control.star
#print axioms LocalDet.Control.zero
#print axioms LocalDet.de_nonneg
#print axioms LocalDet.spin_control

end FiveBox
end YMCS.Marked.FiniteLevel
