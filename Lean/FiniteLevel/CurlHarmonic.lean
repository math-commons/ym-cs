import CurlPoisson
/-!
# Fourier uniqueness for scalar Poisson equations with specified average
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

def coeff (r : Grid L) (f : Point L → ℂ) :=
    ∑ x : Point L, charOf r (-x) * f x

lemma coeff_step (r : Grid L) (f : Point L → ℂ) (a : Axis) :
    coeff r (fun x => 2*f x - f (x + stepVec L a) - f (x - stepVec L a)) =
      (omega L (pitchOf r a):ℂ) * coeff r f := by
  unfold coeff
  simp only [mul_sub,sum_sub_distrib]
  simp only [sub_eq_add_neg]
  have e : ∑ x, charOf r (-x) * (2 * f x) = 2 * ∑ x, charOf r (-x) * f x := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring
  rw [e,Cells.translated f (charOf r) (stepVec L a),Cells.translated f (charOf r) (-stepVec L a)]
  have g := phase_sum L (pitchOf r a)
  push_cast at g
  unfold charOf
  rw [tone_step,tone_back]
  linear_combination -(∑ x, tone L (pitchOf r) (-x) * f x) * g

lemma coeff_laplace (r : Grid L) (f : Point L → ℂ) :
    coeff r (laplace f) = (stiffness r:ℂ) * coeff r f := by
  change (∑ x, charOf r (-x) * ∑ a : Axis, (2*f x - f (x + stepVec L a) - f (x - stepVec L a))) = _
  simp only [mul_sum]
  rw [sum_comm]
  change (∑ a : Axis, coeff r (fun x => 2*f x - f (x + stepVec L a) - f (x - stepVec L a))) = _
  rw [sum_congr rfl (fun a _ => coeff_step r f a),← sum_mul]
  congr 1
  rw [Fin.sum_univ_three]
  simp [stiffness,pitchOf,pitch,denom]

lemma expansion (f : Point L → ℂ) (x : Point L) :
    ∑ r : Grid L, charOf r x * coeff r f = (L:ℂ)^3 * f x := by
  unfold coeff
  simp only [mul_sum,← mul_assoc,← AddChar.map_add_eq_mul,← sub_eq_add_neg]
  rw [sum_comm]
  simp only [← sum_mul,all_tones,sub_eq_zero,ite_mul,zero_mul,Fintype.sum_ite_eq]

theorem harmonic {f : Point L → ℂ} (h : ∀ x, laplace f x = 0) (g : ∑ x, f x = 0) :
    ∀ x, f x = 0 := by
  have e (r : Grid L) : coeff r f = 0 := by
    by_cases w : r = 0
    · subst r
      simp [coeff,static_tone,g]
    have v := coeff_laplace r f
    have u : coeff r (laplace f) = 0 := by simp [coeff,h]
    exact (mul_eq_zero.mp (v.symm.trans u)).resolve_left (Complex.ofReal_ne_zero.mpr (stiff_pos r w).ne')
  intro x
  have t := expansion f x
  simp only [e,mul_zero,sum_const_zero] at t
  have p : (L:ℂ) ≠ 0 := by exact_mod_cast L.prop.ne'
  exact (mul_eq_zero.mp t.symm).resolve_left (pow_ne_zero _ p)

#print axioms coeff_step
#print axioms coeff_laplace
#print axioms expansion
#print axioms harmonic

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
