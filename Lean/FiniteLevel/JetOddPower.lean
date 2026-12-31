import JetOddError
/-!
# Trading one inverse coupling for two orders of the remainder

This comparison uses the common lower bound δ for all chart radii.
-/
set_option autoImplicit false
noncomputable section
open Real
namespace YMCS.Curvature.Jet
variable {δ u t R : ℝ}

lemma factor_nn (ht : 0 < t) (hu : 0 < u) (N : ℕ) :
    0 ≤ loadFactor t u N :=
  pow_nonneg (mul_nonneg (div_nonneg (coefficient_pos _).le hu.le) ht.le) _

lemma monotone_cost (N : ℕ) : coefficient N ≤ coefficient (N+2) := by
  unfold coefficient WordBound.loss
  gcongr
  omega

lemma width_cost (ht : 0 < t) (hd : 0 < δ) (hu : δ ≤ u) (N : ℕ) :
    loadFactor t u N ≤ loadFactor t δ N := by
  unfold loadFactor
  have p := coefficient_pos N
  have h := hd.trans_le hu
  gcongr

def expense (δ R : ℝ) := R * δ^2 + (R * δ^2)^2

lemma expense_nn (δ : ℝ) (hR : 0 ≤ R) : 0 ≤ expense δ R := by
  unfold expense
  positivity

theorem two_more (ht : 0 < t) (hd : 0 < δ) (hu : δ ≤ u) (hR : 0 ≤ R) (N : ℕ) :
    R*t^2 * loadFactor t u N ≤ R*δ^2 * loadFactor t δ (N+2) := by
  have hp := coefficient_pos N
  have hp' := coefficient_pos (N+2)
  have a := le_trans (width_cost ht hd hu N) (show loadFactor t δ N ≤
      (coefficient (N+2) / δ * t)^N by unfold loadFactor; gcongr; exact monotone_cost N)
  have c : 1 ≤ coefficient (N+2) := by
    unfold coefficient
    linarith only [WordBound.loss_one (N+2)]
  have w : t^2 ≤ δ^2 * (coefficient (N+2) / δ * t)^2 := by
    rw [← mul_pow,← mul_assoc,mul_div_cancel₀ _ hd.ne']
    gcongr
    exact le_mul_of_one_le_left ht.le c
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left w hR) a
    (factor_nn ht (hd.trans_le hu) N) (by positivity)) ?_
  rw [loadFactor,pow_add]
  exact le_of_eq (by ring)

theorem pair_more (ht : 0 < t) (hd : 0 < δ) (hu : δ ≤ u) (hR : 0 ≤ R) :
    pairLoad t u (R*t^2) ≤ expense δ R * loadFactor t δ 8 := by
  rw [pairLoad,expense,add_mul,pow_two (R*t^2),mul_assoc (R*t^2) (R*t^2)]
  refine add_le_add (two_more ht hd hu hR 6) ?_
  calc
    _ ≤ R*t^2 * (R*δ^2 * loadFactor t δ 6) :=
      mul_le_mul_of_nonneg_left (two_more ht hd hu hR 4) (by positivity)
    _ = R*δ^2 * (R*t^2 * loadFactor t δ 6) := by ring
    _ ≤ R*δ^2 * (R*δ^2 * loadFactor t δ 8) :=
      mul_le_mul_of_nonneg_left (two_more ht hd le_rfl hR 6) (by positivity)
    _ = _ := by ring

#print axioms pair_more
end YMCS.Curvature.Jet
end
