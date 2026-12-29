import CrossPressureTests

/-!
# Two subspaces outside a finite trial space

The largest eigenvalue of the scalar majorant controls the full quadratic
form. The test also has a square-root-free form at any target contraction.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}

def top (f h b : ℝ) := (f + h + √((f-h)^2 + 4*b^2))/2

lemma top_diag (f h b : ℝ) : f ≤ top f h b ∧ h ≤ top f h b := by
  have a := Real.sqrt_le_sqrt (show (f-h)^2 ≤ (f-h)^2 + 4*b^2 by nlinarith)
  rw [sqrt_sq_eq_abs] at a
  obtain ⟨u,v⟩ := abs_le.mp a
  unfold top
  constructor <;> linarith

lemma top_nonneg (a : 0 ≤ f) (h b : ℝ) : 0 ≤ top f h b := a.trans (top_diag ..).1

lemma top_identity (f h b : ℝ) : (top f h b - f) * (top f h b - h) = b^2 := by
  unfold top
  nlinarith only [Real.sq_sqrt (show 0 ≤ (f-h)^2 + 4*b^2 by positivity)]

theorem target_iff (f h b q : ℝ) :
    top f h b ≤ q ↔ f ≤ q ∧ h ≤ q ∧ b^2 ≤ (q-f)*(q-h) := by
  constructor
  · intro a
    obtain ⟨c,d⟩ := top_diag f h b
    refine ⟨c.trans a,d.trans a,?_⟩
    rw [← top_identity f h b]
    exact mul_le_mul (sub_le_sub_right a _) (sub_le_sub_right a _) (sub_nonneg.mpr d)
      (sub_nonneg.mpr (c.trans a))
  rintro ⟨a,c,d⟩
  have e : √((f-h)^2 + 4*b^2) ≤ 2*q-f-h := (sqrt_le_iff.mpr ⟨by linarith,by nlinarith⟩)
  unfold top
  linarith

theorem contract_iff (f h b : ℝ) :
    top f h b < 1 ↔ f < 1 ∧ h < 1 ∧ b^2 < (1-f)*(1-h) := by
  constructor
  · intro a
    obtain ⟨c,d⟩ := top_diag f h b
    refine ⟨c.trans_lt a,d.trans_lt a,?_⟩
    rw [← top_identity f h b]
    nlinarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr (c.trans_lt a)),
      mul_nonneg (sub_pos.mpr a).le (sub_nonneg.mpr d)]
  rintro ⟨a,c,d⟩
  have e : √((f-h)^2 + 4*b^2) < 2-f-h :=
    (sqrt_lt (by positivity) (by linarith)).mpr (by nlinarith)
  unfold top
  linarith

theorem two_forms (f h b x y : ℝ) :
    f*x^2 + 2*b*x*y + h*y^2 ≤ top f h b * (x^2+y^2) := by
  obtain ⟨a,c⟩ := top_diag f h b
  have v := top_identity f h b
  rcases a.eq_or_lt with d|d
  · rw [← d,sub_self,zero_mul] at v
    have z : b = 0 := by nlinarith
    rw [z] at c d ⊢
    nlinarith only [mul_le_mul_of_nonneg_right c (sq_nonneg y),congrArg (· * x^2) d]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr d)
  nlinarith only [sq_nonneg ((top f h b - f)*x - b*y),congrArg (· * y^2) v]

lemma sum_suffices (a : 0 ≤ f) (c : 0 ≤ h) (d : b^2 ≤ f*h) : top f h b ≤ f+h := by
  rw [target_iff]
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem log_test (p : 0 < q) (a : 0 < t) :
    q ≤ exp (-M*t) ↔ M ≤ -log q / t := by
  rw [← Real.log_le_iff_le_exp p,le_div_iff₀ a]
  constructor <;> intro e <;> linarith

end YMCS.Five.Exterior.Slab
