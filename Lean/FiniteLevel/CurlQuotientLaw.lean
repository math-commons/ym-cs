import CurlRepresent
/-!
# Uniqueness modulo flat links and covariance independent of the choice of inverse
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

lemma energy_nn (A : Links L ℝ) : 0 ≤ energy A A := by
  exact div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_self_nonneg _) (by norm_num)

lemma energy_kernel {A : Links L ℝ} (h : energy A A = 0) (x : Point L) (a b : Axis) :
    face A x a b = 0 := by
  unfold energy at h
  have w := (div_eq_zero_iff.mp h).resolve_right (by norm_num)
  have u := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_self_nonneg _)).mp w x (mem_univ _)
  have v := (sum_eq_zero_iff_of_nonneg (fun _ _ => sum_nonneg fun _ _ =>
    mul_self_nonneg _)).mp u a (mem_univ _)
  have e := (sum_eq_zero_iff_of_nonneg (fun _ _ => mul_self_nonneg _)).mp v b (mem_univ _)
  exact (mul_eq_zero.mp e).elim id id

theorem form_kernel (A : Config L) : form A A = 0 ↔ flat A := by
  constructor
  · intro e c
    exact energy_kernel ((sum_eq_zero_iff_of_nonneg fun d _ => energy_nn (A d)).mp e c (mem_univ _))
  intro h
  simp [form,energy,h _ _ _ _]

lemma form_sub (A B C : Config L) : form A (B-C) = form A B - form A C := by
  simp only [form,energy,← sum_sub_distrib,← sub_div]
  refine sum_congr rfl fun d _ => ?_
  congr 1
  refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [face,Pi.sub_apply]
  ring

theorem unique_modulo {B C : Config L} (h : ∀ A, form A B = form A C) : flat (B-C) := by
  rw [← form_kernel,form_sub,h,sub_self]

theorem inverse_pair {F G : Probe L} (h : onCurls F) (g : onCurls G)
    {B : Config L} (e : ∀ A, form A B = G A) :
    ∫ A, F A * G A ∂law L = F B := by
  have t := unique_modulo (B:=dual G) (C:=B) fun A => (represent g A).trans (e A).symm
  rw [probe_moment,← sub_eq_zero,← map_sub]
  exact h _ t

#print axioms energy_nn
#print axioms form_kernel
#print axioms unique_modulo
#print axioms inverse_pair

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
