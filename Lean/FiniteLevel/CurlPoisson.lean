import CurlLaplace
/-!
# Point source minus the uniform background and zero spatial sum
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open FiveBox
open FiveBox.Momentum (angle)
variable {N n i j m k : ℕ} {s : ℝ}

open ProbabilityTheory
open scoped RealInnerProductSpace
variable {v w : Rows} {c d : Color} {t u : ℕ}

open Torus
variable {L : ℕ+}

variable {a b : Axis} {x : Point L}

variable {y : Point L} {r : Grid L}

theorem laplace_green (x : Point L) :
    laplace propagator x = (if x = 0 then 1 else 0) - 1/(L:ℂ)^3 := by
  unfold propagator
  rw [laplace_div,laplace_sum greenTerm]
  simp only [laplace_term,sum_sub_distrib,all_tones,Fintype.sum_ite_eq']
  rw [sub_div]
  have p : (L:ℂ) ≠ 0 := by exact_mod_cast L.prop.ne'
  split <;> simp [p]

lemma green_term_sum (r : Grid L) : ∑ x : Point L, greenTerm r x = 0 := by
  rw [show (∑ x : Point L, greenTerm r x) =
    (∑ x, charOf r x)/(stiffness r:ℂ) by rw [sum_div]; rfl, AddChar.sum_eq_ite]
  by_cases g : r = 0
  · rw [(stiff_zero _).mpr g,Complex.ofReal_zero,div_zero]
  rw [if_neg (mt (char_zero r).mp g),zero_div]

theorem green_sum (L : ℕ+) : ∑ x : Point L, propagator x = 0 := by
  unfold propagator
  rw [← sum_div,sum_comm]
  simp [green_term_sum]

lemma green_symm (x : Point L) : propagator (-x) = conj (propagator x) := by
  simp only [propagator,greenTerm,map_div₀,map_sum,map_pow,map_natCast,Complex.conj_ofReal,
    Cells.inv_char]

lemma mono_kernel (r : Grid L) (x y : Point L) :
    charOf r x * conj (charOf r y) = charOf r (x-y) := by
  rw [Cells.inv_char,sub_eq_add_neg,AddChar.map_add_eq_mul]

#print axioms laplace_green
#print axioms green_sum
#print axioms green_symm
#print axioms mono_kernel

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
