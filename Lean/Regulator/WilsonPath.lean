import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
The Wilson elimination path in Chapter 3.  R can be the endomorphism
ring of the spin and color space on all sites.  T is the adjoint of S.
Only the displayed identities on the shifts are used here.
-/

namespace YMCS.WilsonPath

open Finset

variable {R : Type*} [Ring R]

theorem split (S T B C : R) (unitary : T * S = 1) :
    (1-T + (B-1-C)) * (1-S + (B-1+C)) - (B-1-C)*(B-1+C) =
    (1-T)*B*(1-S) + (B-T*B*S) + (C*S-T*C) := by
  calc
    _ = (1-T)*B*(1-S) + (B-T*B*S) + (C*S-T*C) + (T*S-1) := by noncomm_ring
    _ = _ := by rw [unitary, sub_self, add_zero]

/-- Project the source after iterating around the retained layers. -/
theorem retained (P S A : R) {m : ℕ} (hm : 0 < m)
    (proj : P*P = P) (ac : P*A = A*P) (seam : P*S^m = S^m*P)
    (disjoint : ∀ r < m, r ≠ 0 → P*S^r*P = 0) :
    (∑ r ∈ range m, P*S^r) * (1-S+P*A) = (1-S^m+A)*P := by
  have h : (∑ r ∈ range m, P*S^r)*P = P := by
    rw [sum_mul, sum_eq_single_of_mem 0 (mem_range.mpr hm)]
    · rw [pow_zero, mul_one, proj]
    · exact fun i hi hne => disjoint _ (mem_range.mp hi) hne
  have f : (∑ r ∈ range m, P*S^r) * (1-S) = P - S^m*P := by
    rw [← mul_sum, mul_assoc, ← neg_sub S, mul_neg, geom_sum_mul]
    rw [neg_sub, mul_sub, mul_one, seam]
  rw [mul_add, f, ← mul_assoc, h, ac, add_mul, sub_mul, one_mul]

/-- The two parts of the solution along open chains. -/
theorem recover (Q S P A : R) {m : ℕ}
    (nil : (Q*S)^m = 0) (comp : Q+P=1) (qp : Q*P=0) :
    (∑ r ∈ range m, (Q*S)^r) * (P+Q*(1-S+P*A)) = 1 := by
  have eq : P+Q*(1-S+P*A) = 1-Q*S := by
    rw [mul_add, ← mul_assoc, qp, zero_mul, add_zero, mul_sub, mul_one,
      ← add_sub_assoc, add_comm P, comp]
  rw [eq, ← neg_sub (Q*S), mul_neg, geom_sum_mul, nil, zero_sub, neg_neg]

variable {V : Type*} [SeminormedAddCommGroup V]

theorem source (z : ℕ → V) (m : ℕ) :
    ‖∑ r ∈ range m, z r‖^2 ≤ (m : ℝ) * ∑ r ∈ range m, ‖z r‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa using sum_mul_sq_le_sq_mul_sq (range m) (fun _ => (1 : ℝ)) (fun i => ‖z i‖)


/-- Squared estimates on the retained source and the repeated copies yield
the open-chain estimate. The factor κ is 1 on flat fields and 2 on the cap. -/
theorem open_bound {m κ f x p z : ℝ}
    (hm : 0 ≤ m) (hk : 0 ≤ κ) (hf : 0 ≤ f)
    (coarse : p^2 ≤ κ^2 * (m*f^2))
    (copies : z^2 = m*p^2) (recovery : x ≤ z + m*f) :
    x ≤ (κ+1)*m*f := by
  have up : z^2 ≤ (κ*m*f)^2 := by
    rw [copies]
    linarith only [mul_le_mul_of_nonneg_left coarse hm]
  have hz : z ≤ κ*m*f := by
    by_contra! gt
    exact (not_lt_of_ge up) (pow_lt_pow_left₀ gt (by positivity) (by decide))
  linarith

/-- Norm comparison along the entire interpolation. x is the vector norm,
a the transverse image norm, d the ordinary Wilson image norm, f the
interpolated image norm and b the image norm at the open endpoint. -/
theorem path {a d f x b u ε : ℝ} (hx : 0 ≤ x)
    (hd : 0 ≤ d) (low : x ≤ a + d) (err : a^2 ≤ d^2 + 4*ε*x^2)
    (he : 0 ≤ ε) (full : d ≤ f + (1-u)*a) (start : b ≤ f + u*a) :
    b ≤ 2*f + 4*ε*x := by
  have near : a ≤ d + 4*ε*x := by
    by_contra! gt
    have strict : 0 < a + d := by nlinarith [mul_nonneg he hx]
    have step := mul_lt_mul_of_pos_right gt strict
    nlinarith only [err, step, mul_le_mul_of_nonneg_left low
      (show 0 ≤ 4*ε*x by positivity)]
  linarith only [near, full, start]


theorem absorb {m f x b ε : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x)
    (small : 24*m*ε ≤ 1)
    (endpoint : x ≤ 3*m*b) (step : b ≤ 2*f + 4*ε*x) :
    x ≤ 12*m*f := by
  linarith only [endpoint, mul_le_mul_of_nonneg_right small hx,
    mul_le_mul_of_nonneg_left step hm]

theorem flat {m f x b : ℝ} (hm : 0 ≤ m)
    (endpoint : x ≤ 2*m*b) (step : b ≤ 2*f) :
    x ≤ 4*m*f := by
  linarith only [endpoint, mul_le_mul_of_nonneg_left step hm]

end YMCS.WilsonPath
