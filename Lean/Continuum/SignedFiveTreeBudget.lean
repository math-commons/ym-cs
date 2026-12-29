import SignedFiveSlopeIdentity
/-! A fixed polynomial cost can always be paid for by the signed rejection estimate. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


open Torus.Bridge
variable {q : Mesh 1} {n d h j : ℕ} {b c t u v D B K : ℝ}
variable {s : Set ℝ} {f g : ℝ → ℂ}

variable {x : Fin n → Site N} {p : Fin n → Label} {S : Finset (Fin n)}

variable {i : Fin n} {X : Samples n} {z : ℂ}

variable {J J₀ : (Field N → ℂ) → ℂ} {y : Site N} {l : List (Fin n)}
variable {u₀ v₀ z₀ w₀ : ℂ} {C E ε : ℝ} {R R₁ : Selection}

lemma step_bound (q : Mesh 1) : q.a ≤ 4 / scaleCount q := by
  have x₀ := scale_below (cell_in q)
  rw [beta,mul_one,le_div_iff₀ q.pos] at x₀
  rw [le_div_iff₀ (count_positive q),mul_comm]
  exact x₀

lemma step_power (L : Period) (C : ℝ) (n j : ℕ) :
    ∀ᶠ q in approach thermalNode L,
      |C| * scaleCount q ^ n * q.a^(j+n+1) ≤ 1 / scaleCount q ^ j := by
  filter_upwards [(ref_infty L).eventually (eventually_ge_atTop (|C| * 4^(j+n+1)))] with q e
  have u₁ := count_positive q
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ q.pos.le (step_bound q) (j+n+1))
    (by positivity : 0 ≤ |C| * scaleCount q^n)).trans ?_
  rw [div_pow,pow_succ (scaleCount q),pow_add (scaleCount q)]
  field_simp
  exact e

lemma sum_sites {f₁ f₂ : Site N → ℂ} (v : paysCount N (D*scaleCount q^3))
    (a : ∀ y, ‖f₁ y - f₂ y‖ ≤ C*ε) (p₀ : 0 ≤ ε) :
    ‖6*(∑ y, f₁ y) - 6*(∑ y, f₂ y)‖ ≤ |6*D*(|C|)| * scaleCount q^3 * ε := by
  rw [← mul_sub,← sum_sub_distrib,norm_mul,show ‖(6:ℂ)‖ = 6 by norm_num]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun y _ => a y))
    (by norm_num : (0:ℝ) ≤ 6)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have w := mul_le_mul_of_nonneg_right (le_abs_self C) p₀
  have t₀ := (count_positive q).le
  calc
    _ ≤ 6*(D*scaleCount q^3*(|C| * ε)) :=
      mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (Fintype.card (Site N)))).trans
        (mul_le_mul_of_nonneg_right v (by positivity))) (by norm_num)
    _ = 6*D* |C| * scaleCount q^3 * ε := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) p₀

end YMCS.Marked.Shell.LocalPhase
end
